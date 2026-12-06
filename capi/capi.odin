// Package capi is loki's C API: procs with the C calling convention, exported
// from a shared library (libloki.so) for any language that can call C. The
// header is include/loki.h.
//
// Literals are DIMACS-style signed numbers: variable 1 is 1, its negation -1.
// Every proc checks its arguments and returns an error code (a negative
// number) instead of panicking, because a panic here would end the caller's
// whole process.
package capi

import loki ".."
import "base:runtime"
import "core:fmt"

// C's int64_t carries loki's int; the two must be the same size.
#assert(size_of(int) == size_of(i64))

// Solve results, the same numbers as IPASIR and SAT competition exit codes.
UNKNOWN :: 0
SAT :: 10
UNSAT :: 20

// Error codes. Every one is negative, so a proc that returns a variable
// (always >= 1) or a value (0 or 1) can return an error instead.
OK :: 0
ERR_NULL :: -1 // a pointer argument was NULL
ERR_LITERAL :: -2 // 0, or a variable the model doesn't have
ERR_COUNT :: -3 // a negative length
ERR_NO_SOLUTION :: -4 // no solution to read: no Sat solve since the last change
ERR_LIMIT :: -5 // the model is full: no more variables fit in an int32_t
ERR_INT_VAR :: -6 // an integer variable the model doesn't have
ERR_ARGUMENT :: -7 // an op that isn't LE, GE, or EQ, or an empty domain
ERR_OVERFLOW :: -8 // numbers too large for loki's arithmetic (see loki.SUM_LIMIT)

// ERROR_SIZE gives room for one message, NUL included.
ERROR_SIZE :: 256

LE :: 1
GE :: 2
EQ :: 3

// Handle is what C sees as loki_model: a model plus its last solution.
Handle :: struct {
	model:     loki.Model,
	solution:  []bool, // from the last loki_solve that said SAT; nil otherwise
	objective: Maybe(int), // the objective of that solution, after loki_minimize or loki_maximize
	error:     [ERROR_SIZE]u8, // NUL-terminated; empty after a call that succeeded
}

// Bound is which literal int_literal makes.
@(private)
Bound :: enum {
	Ge,
	Le,
	Eq,
}

// capi_allocator, when set, is the allocator the exported procs use on this
// thread. Tests set it to a tracking allocator; C callers never do.
@(thread_local)
capi_allocator: runtime.Allocator

// capi_context is the context the exported procs run in. A proc "c" has no
// context of its own, and loki's procs need one for their allocator.
@(private)
capi_context :: proc "contextless" () -> runtime.Context {
	c := runtime.default_context()
	if capi_allocator.procedure != nil {
		c.allocator = capi_allocator
	}
	return c
}

// loki_model_new returns a new, empty model. Free it with loki_model_free.
@(export)
loki_model_new :: proc "c" () -> ^Handle {
	context = capi_context()
	return new(Handle)
}

// loki_model_free frees h, its constraints and its last solution. A nil h
// does nothing.
@(export)
loki_model_free :: proc "c" (h: ^Handle) {
	context = capi_context()
	if h == nil {
		return
	}
	delete(h.solution)
	loki.model_destroy(&h.model)
	free(h)
}

// loki_new_bool adds a Boolean variable and returns its number: 1 for the
// first, then 2, 3, ... Its negation is minus that number. It returns
// ERR_NULL for a nil h, and ERR_LIMIT once the next number wouldn't fit in an
// i32. A new variable drops the last solution.
@(export)
loki_new_bool :: proc "c" (h: ^Handle) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if h.model.formula.num_vars >= u32(max(i32)) {
		return fail(h, ERR_LIMIT, #procedure, "too many variables")
	}
	forget_solution(h)
	result := loki.new_bool_var(&h.model)
	return i32(loki.lit_var(result) + 1)
}

// loki_add_clause adds "at least one of lits[0..n-1] is true" and returns OK.
// The model copies the literals, so the caller may reuse its array at once.
// n == 0 adds the empty clause, which no solution satisfies (lits may then be
// nil). Errors: ERR_NULL for a nil h, or a nil lits with n > 0; ERR_COUNT for
// n < 0; ERR_LITERAL for a literal that is 0 or names a variable h doesn't
// have. On an error nothing is added. A clause that is added drops the last
// solution.
@(export)
loki_add_clause :: proc "c" (h: ^Handle, lits: [^]i32, n: i32) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	c, code := read_lits(h, #procedure, lits, n)
	if code != OK {
		return code
	}
	defer delete(c)

	forget_solution(h)
	loki.add_clause(&h.model, ..c)
	return OK
}

// loki_solve solves h and returns SAT, UNSAT or UNKNOWN, or ERR_NULL for a
// nil h. It drops the last solution first, and keeps the new one only on SAT,
// for loki_value to read.
@(export)
loki_solve :: proc "c" (h: ^Handle) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	forget_solution(h)

	result, solution := loki.model_solve(&h.model)
	#partial switch result {
	case .Sat:
		h.solution = solution
		return SAT
	case .Unsat:
		return UNSAT
	case:
		return UNKNOWN
	}
}

// loki_value returns 1 if lit is true in h's last solution and 0 if it's
// false. Errors, checked in this order: ERR_NULL for a nil h; ERR_LITERAL for
// a literal that is 0 or names a variable h doesn't have; ERR_NO_SOLUTION when
// there is no solution to read (no SAT solve since the last change).
@(export)
loki_value :: proc "c" (h: ^Handle, lit: i32) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	literal, ok := to_literal(h, lit)
	if !ok {
		return fail_literal(h, #procedure, lit)
	}
	if h.solution == nil {
		return fail(h, ERR_NO_SOLUTION, #procedure, "no solution to read")
	}

	value := h.solution[loki.lit_var(literal)]
	return 1 if value == (lit > 0) else 0
}

// to_literal turns a C literal into a loki Literal. It reports false for 0
// and for a variable past h's last one. The bounds are compared in i64, so
// -x can't overflow for x = min(i32).
@(private)
to_literal :: proc(h: ^Handle, x: i32) -> (loki.Literal, bool) {
	limit := i64(h.model.formula.num_vars)
	value := i64(x)
	if value == 0 || value < -limit || value > limit {
		return {}, false
	}
	return loki.lit_from_dimacs(int(x)), true
}

// forget_solution drops h's last solution and its objective.
// no longer be a solution.
@(private)
forget_solution :: proc(h: ^Handle) {
	delete(h.solution)
	h.solution = nil
	h.objective = nil
}

// fail records the message for an error in h and returns code. caller is the
// exported proc's name; the message is cut short if it doesnt fit.
@(private)
fail :: proc(h: ^Handle, code: i32, caller: string, format: string, args: ..any) -> i32 {
	head := fmt.bprintf(h.error[:ERROR_SIZE - 1], "%s: ", caller)
	rest := fmt.bprintf(h.error[len(head):ERROR_SIZE - 1], format, ..args)
	h.error[len(head) + len(rest)] = 0
	return code
}

// begin clears h's error message: each call reports only its own error.
@(private)
begin :: proc(h: ^Handle) {
	h.error[0] = 0
}


// /* the message of the last call on m or "" if it succeeded. The string
// belongs to m: it changes with m's next call and goes away with
// loki_model free. For a NULL m, a fixed message. */
// loki_last_error returns the message of h's last call, or "" if it
// succeeded. The string belongs to h: it changes with h's next call and goes
// away with loki_model_free.
@(export)
loki_last_error :: proc "c" (h: ^Handle) -> cstring {
	if h == nil {
		return "loki_last_error: the model is NULL"
	}
	return cstring(raw_data(h.error[:]))
}

// loki_add_at_most_one adds "at most one of lits[0..n-1] is
// true". Arguments, errors and copying as for loki_add_clause.
@(export)
loki_add_at_most_one :: proc "c" (h: ^Handle, lits: [^]i32, n: i32) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	c, code := read_lits(h, #procedure, lits, n)
	if code != OK {
		return code
	}
	defer delete(c)

	forget_solution(h)
	loki.add_at_most_one(&h.model, c)
	return OK
}

// loki_add_exactly_one adds "exactly one of lits[0..n-1] is
// true". Arguments, errors and copying as for loki_add_clause.
@(export)
loki_add_exactly_one :: proc "c" (h: ^Handle, lits: [^]i32, n: i32) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	c, code := read_lits(h, #procedure, lits, n)
	if code != OK {
		return code
	}
	defer delete(c)

	forget_solution(h)
	loki.add_exactly_one(&h.model, c)
	return OK
}

// loki_add_linear adds "the sum of weights[i] over the true lits[i] (op) k",
// for op LE, GE or EQ. weights may be nil, meaning 1 each. Errors: those of
// read_lits; ERR_ARGUMENT for a bad op; ERR_OVERFLOW if abs(k) plus every
// abs(weight) is past loki.SUM_LIMIT. On an error nothing is added. A sum that
// is added drops the last solution.
@(export)
loki_add_linear :: proc "c" (
	h: ^Handle,
	lits: [^]i32,
	weights: [^]i64,
	n: i32,
	op: i32,
	k: i64,
) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	c, code := read_lits(h, #procedure, lits, n)
	if code != OK {
		return code
	}
	defer delete(c)

	o, ok := to_op(op)
	if !ok {
		return fail(h, ERR_ARGUMENT, #procedure, "op %d is not LOKI_LE, LOKI_GE or LOKI_EQ", op)
	}

	w := weights[:n] if weights != nil else nil
	if !loki.sum_fits(transmute([]int)w, int(n), int(k)) {
		return fail(h, ERR_OVERFLOW, #procedure, "weights or k too large: see LOKI_SUM_LIMIT")
	}

	forget_solution(h)
	loki.add_linear(&h.model, c, transmute([]int)w, o, int(k))
	return OK
}

// loki_new_int adds an integer variable that takes one value from lo to hi,
// and returns its number: 0 for the first, then 1, 2, ... Errors: ERR_NULL;
// ERR_ARGUMENT if lo > hi; ERR_OVERFLOW if lo or hi is outside
// -loki.SUM_LIMIT..loki.SUM_LIMIT; ERR_LIMIT if the number wouldn't fit in an
// i32. A new variable drops the last solution.
@(export)
loki_new_int :: proc "c" (h: ^Handle, lo, hi: i64) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if lo > hi {
		return fail(h, ERR_ARGUMENT, #procedure, "empty domain %d..%d", lo, hi)
	}
	// Each end on its own, as new_int_var checks it: lo <= hi, so these two
	// cover the whole domain.
	if lo < -i64(loki.SUM_LIMIT) || hi > i64(loki.SUM_LIMIT) {
		return fail(h, ERR_OVERFLOW, #procedure, "value too large: see LOKI_SUM_LIMIT")
	}
	if len(h.model.ints) >= int(max(i32)) {
		return fail(h, ERR_LIMIT, #procedure, "too many integer variables")
	}
	forget_solution(h)
	result := loki.new_int_var(&h.model, int(lo), int(hi))
	return i32(result)
}

// loki_int_ge writes the literal [x >= v] to lit and returns OK. See
// int_literal.
@(export)
loki_int_ge :: proc "c" (h: ^Handle, x: i32, v: i64, lit: ^i32) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}

	begin(h)
	return int_literal(h, #procedure, x, v, lit, .Ge)
}

// loki_int_le writes the literal [x <= v] to lit and returns OK. See
// int_literal.
@(export)
loki_int_le :: proc "c" (h: ^Handle, x: i32, v: i64, lit: ^i32) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	return int_literal(h, #procedure, x, v, lit, .Le)
}

// loki_int_eq writes a literal that is true exactly when x == v to lit and
// returns OK. See int_literal.
@(export)
loki_int_eq :: proc "c" (h: ^Handle, x: i32, v: i64, lit: ^i32) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	return int_literal(h, #procedure, x, v, lit, .Eq)
}

// loki_add_int_linear adds "the sum of coefs[i] * vars[i] (op) k". coefs may
// be nil, meaning 1 each. Errors: ERR_NULL (h, or vars with n > 0);
// ERR_COUNT; ERR_INT_VAR; ERR_ARGUMENT for a bad op; ERR_OVERFLOW if the
// numbers don't fit (see loki.int_linear_fits). On an error nothing is added.
// A sum that is added drops the last solution.
@(export)
loki_add_int_linear :: proc "c" (
	h: ^Handle,
	vars: [^]i32,
	coefs: [^]i64,
	n: i32,
	op: i32,
	k: i64,
) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	xs, code := read_int_vars(h, #procedure, vars, n)
	if code != OK {
		return code
	}
	defer delete(xs)

	o, ok := to_op(op)
	if !ok {
		return fail(h, ERR_ARGUMENT, #procedure, "op %d is not LOKI_LE, LOKI_GE or LOKI_EQ", op)
	}

	a := coefs[:n] if coefs != nil else nil
	if !loki.int_linear_fits(&h.model, xs, transmute([]int)a, int(k)) {
		return fail(h, ERR_OVERFLOW, #procedure, "numbers too large: see LOKI_SUM_LIMIT")
	}

	forget_solution(h)
	loki.add_int_linear(&h.model, xs, transmute([]int)a, o, int(k))

	return OK
}

// loki_int_value writes x's value in h's last solution to value and returns
// OK. Errors, checked in this order: ERR_NULL (h or value), ERR_INT_VAR,
// ERR_NO_SOLUTION.
@(export)
loki_int_value :: proc "c" (h: ^Handle, x: i32, value: ^i64) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if value == nil {
		return fail(h, ERR_NULL, #procedure, "value is NULL")
	}
	if !int_var_ok(h, x) {
		return fail_int_var(h, #procedure, x)
	}
	if h.solution == nil {
		return fail(h, ERR_NO_SOLUTION, #procedure, "no solution to read")
	}

	v := loki.int_value(&h.model, loki.Int_Var(x), h.solution)
	value^ = i64(v)
	return OK
}

// optimize is loki_minimize and loki_maximize: the objective is the sum of
// weights[i] over the true lits[i], plus the sum of coefs[i] * vars[i]. On SAT
// the best solution is kept, and its objective for loki_objective_value.
// Errors: those of read_lits and read_int_vars; ERR_OVERFLOW if the
// objective doesn't fit (see loki.goal_fits); ERR_LIMIT if the integer
// variable the objective needs wouldn't fit.
@(private)
optimize :: proc(
	h: ^Handle,
	caller: string,
	lits: [^]i32,
	weights: [^]i64,
	n_lits: i32,
	vars: [^]i32,
	coefs: [^]i64,
	n_vars: i32,
	maximize: bool,
) -> i32 {
	c, code := read_lits(h, caller, lits, n_lits)
	if code != OK {
		return code
	}
	defer delete(c)
	xs: []loki.Int_Var
	xs, code = read_int_vars(h, caller, vars, n_vars)
	if code != OK {
		return code
	}
	defer delete(xs)

	goal := loki.Goal {
		lits    = c,
		weights = transmute([]int)(weights[:n_lits] if weights != nil else nil),
		vars    = xs,
		coefs   = transmute([]int)(coefs[:n_vars] if coefs != nil else nil),
	}
	if !loki.goal_fits(&h.model, goal) {
		return fail(h, ERR_OVERFLOW, caller, "objective too large: see LOKI_SUM_LIMIT")
	}
	if len(h.model.ints) >= int(max(i32)) {
		return fail(h, ERR_LIMIT, caller, "too many integer variables")
	}

	forget_solution(h)
	result: loki.Result
	value: int
	solution: []bool
	if maximize {
		result, value, solution = loki.model_maximize(&h.model, goal)
	} else {
		result, value, solution = loki.model_minimize(&h.model, goal)
	}
	#partial switch result {
	case .Sat:
		h.solution = solution
		h.objective = value
		return SAT
	case .Unsat:
		return UNSAT
	case:
		return UNKNOWN
	}
}

// loki_minimize solves h for the smallest objective. See optimize. Each call
// adds one integer variable and one constraint to h.
@(export)
loki_minimize :: proc "c" (
	h: ^Handle,
	lits: [^]i32,
	weights: [^]i64,
	n_lits: i32,
	vars: [^]i32,
	coefs: [^]i64,
	n_vars: i32,
) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	return optimize(h, #procedure, lits, weights, n_lits, vars, coefs, n_vars, false)
}

// loki_maximize solves h for the largest objective. See optimize. Each call
// adds one integer variable and one constraint to h.
@(export)
loki_maximize :: proc "c" (
	h: ^Handle,
	lits: [^]i32,
	weights: [^]i64,
	n_lits: i32,
	vars: [^]i32,
	coefs: [^]i64,
	n_vars: i32,
) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	return optimize(h, #procedure, lits, weights, n_lits, vars, coefs, n_vars, true)
}

// loki_objective_value writes the objective of h's last solution to value and
// returns OK. Errors: ERR_NULL (h or value); ERR_NO_SOLUTION unless the last
// solution came from loki_minimize or loki_maximize.
@(export)
loki_objective_value :: proc "c" (h: ^Handle, value: ^i64) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if value == nil {
		return fail(h, ERR_NULL, #procedure, "value is NULL")
	}
	objective, ok := h.objective.?
	if !ok {
		return fail(
			h,
			ERR_NO_SOLUTION,
			#procedure,
			"no objective value: minimize or maximize first",
		)
	}

	value^ = i64(objective)
	return OK
}

// read_lits copies n C literals into a new slice the caller deletes. On an
// error it returns nil and the code, with the message recorded: ERR_COUNT for
// n < 0, ERR_NULL for a nil lits with n > 0, ERR_LITERAL for the first bad
// literal.
@(private)
read_lits :: proc(h: ^Handle, caller: string, lits: [^]i32, n: i32) -> ([]loki.Literal, i32) {
	if n < 0 {
		return nil, fail(h, ERR_COUNT, caller, "negative length %d", n)
	}
	if lits == nil && n > 0 {
		return nil, fail(h, ERR_NULL, caller, "lits is NULL")
	}
	c := make([]loki.Literal, n)

	for x, i in lits[:n] {
		literal, ok := to_literal(h, x)
		if !ok {
			delete(c)
			return nil, fail_literal(h, caller, x)
		}
		c[i] = literal
	}

	return c, OK
}

// fail_literal records ERR_LITERAL for x.
@(private)
fail_literal :: proc(h: ^Handle, caller: string, x: i32) -> i32 {
	return fail(
		h,
		ERR_LITERAL,
		caller,
		"no literal %d in a model with %d variables",
		x,
		h.model.formula.num_vars,
	)
}

// to_op turns LE, GE, or EQ into a Linear_Op.
@(private)
to_op :: proc(op: i32) -> (loki.Linear_Op, bool) {
	switch op {
	case LE:
		return .Le, true
	case GE:
		return .Ge, true
	case EQ:
		return .Eq, true
	}
	return {}, false
}


// int_var_ok reports whether h has integer variable x. They're numbered from
// 0, so 0 is the first one.
@(private)
int_var_ok :: proc(h: ^Handle, x: i32) -> bool {
	return x >= 0 && int(x) < len(h.model.ints)
}

// fail_int_var records ERR_INT_VAR for x.
@(private)
fail_int_var :: proc(h: ^Handle, caller: string, x: i32) -> i32 {
	return fail(
		h,
		ERR_INT_VAR,
		caller,
		"no integer variable %d in a model with %d",
		x,
		len(h.model.ints),
	)
}

// has_room returns true if n more variables would fit in h, false if not. It
// does not check for a nil h, and does not count integer variables, which
// are not limited by the DIMACS format.
@(private)
has_room :: proc(h: ^Handle, n: int) -> bool {
	return int(h.model.formula.num_vars) + n <= int(max(i32))
}

// read_int_vars copies n C integer variable numbers into a new slice the caller deletes.
// On an error it returns nil and the code, with the message recorded: ERR_COUNT
// for n < 0, ERR_NULL for a nil vars with n > 0, ERR_INT_VAR for the first bad variable.
@(private)
read_int_vars :: proc(h: ^Handle, caller: string, vars: [^]i32, n: i32) -> ([]loki.Int_Var, i32) {
	if n < 0 {
		return nil, fail(h, ERR_COUNT, caller, "negative length %d", n)
	}
	if vars == nil && n > 0 {
		return nil, fail(h, ERR_NULL, caller, "vars is NULL")
	}
	c := make([]loki.Int_Var, n)

	for x, i in vars[:n] {
		if !int_var_ok(h, x) {
			delete(c)
			return nil, fail_int_var(h, caller, x)
		}
		c[i] = loki.Int_Var(x)
	}
	return c, OK
}

// to_dimacs turns a loki Literal into a C literal.
@(private)
to_dimacs :: proc(l: loki.Literal) -> i32 {
	v := i32(loki.lit_var(l)) + 1
	return -v if l & 1 == 1 else v
}

// int_literal is loki_int_ge, loki_int_le and loki_int_eq: it writes the
// literal for "x (bound) v" to lit and returns OK. Errors: ERR_NULL for a nil
// lit, ERR_INT_VAR, ERR_LIMIT (the literal might need variables that don't
// fit). It may add variables and clauses, so it drops the last solution.
@(private)
int_literal :: proc(h: ^Handle, caller: string, x: i32, v: i64, lit: ^i32, bound: Bound) -> i32 {
	if lit == nil {
		return fail(h, ERR_NULL, caller, "lit is NULL")
	}
	if !int_var_ok(h, x) {
		return fail_int_var(h, caller, x)
	}
	if !has_room(h, 4) {
		return fail(h, ERR_LIMIT, caller, "too many variables")
	}
	forget_solution(h)

	l: loki.Literal
	switch bound {
	case .Ge:
		l = loki.int_ge(&h.model, loki.Int_Var(x), int(v))
	case .Le:
		l = loki.int_le(&h.model, loki.Int_Var(x), int(v))
	case .Eq:
		l = loki.int_eq(&h.model, loki.Int_Var(x), int(v))
	}

	lit^ = to_dimacs(l)
	return OK
}
