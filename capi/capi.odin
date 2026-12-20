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
import "base:intrinsics"
import "base:runtime"
import "core:fmt"
import "core:strings"
import "core:time"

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
ERR_ARGUMENT :: -7 // a bad value: an op that isn't LE, GE or EQ, an empty domain, bad options, a rule out of place
ERR_OVERFLOW :: -8 // numbers too large for loki's arithmetic (see loki.SUM_LIMIT)

// ERROR_SIZE gives room for one message, NUL included.
ERROR_SIZE :: 256

LE :: 1
GE :: 2
EQ :: 3

// Optimization profiles for Options.profile.
PROFILE_DEFAULT :: 0
PROFILE_COVERAGE :: 1 // see loki.search_coverage_profile
PROFILE_FULL_ROOT :: 2
PROFILE_ADAPTIVE :: 3
PROFILE_BOUNDS :: 4
PROFILE_PARTITION :: 5
PROFILE_BRANCH :: 6
PROFILE_BINARY_TREE :: 7
PROFILE_BINARY_AUTO :: 8

// Stable C values, independent of the internal enum order.
INITIAL_DEFAULT :: 0
INITIAL_COEFFICIENTS :: 1
INITIAL_RELAXATION :: 2
INITIAL_SELECTIVE :: 3

// LIMIT_MAX is one more than the largest time_limit or max_work, in seconds,
// that Options takes (as the CLI does): more would overflow a time.Duration.
LIMIT_MAX :: 1e9

// Handle is what C sees as loki_model: a model, a solver for it that is kept
// from one solve to the next, and what the last call found.
Handle :: struct {
	model:       loki.Model,
	solver:      Maybe(loki.Solver), // for model as it was at solver_size; see solver_for
	solver_size: Model_Size,
	sat:         bool, // a SAT model with no Boolean variables has an empty solution
	solution:    []bool,
	costs:       []int, // each goal's value in that solution, after an optimization
	optimal:     bool, // those values are proven best
	final_bound: Maybe(int),
	bound:       Maybe(int), // no solution beats this on the first goal, after an optimization said SAT or UNKNOWN
	stats:       Maybe(Search_Stats), // available after any optimization, even without a solution
	unsat:       bool, // the last solve said UNSAT: failed and broken are its explanation
	failed:      [dynamic]loki.Literal, // the assumptions to blame (rule labels among them)
	broken:      [dynamic]cstring, // the names of the rules to blame, owned here
	error:       [ERROR_SIZE]u8, // NUL-terminated; empty after a call that succeeded
}

// Model_Size is how much a model holds. A model only ever grows, so a change
// to it, a hint included, changes its size: the kept solver must be remade.
@(private)
Model_Size :: struct {
	vars,
	clauses,
	linears,
	int_domains,
	int_lits,
	int_linears,
	int_maxes,
	hints,
	int_hints,
	rules: int,
}

// Goal is loki_goal in loki.h: one objective.
Goal :: struct {
	lits:    [^]i32,
	weights: [^]i64, // nil for 1 each
	vars:    [^]i32,
	coefs:   [^]i64, // nil for 1 each
	n_lits:  i32,
	n_vars:  i32,
}
#assert(size_of(Goal) == 40)

// Stop is what C sees as loki_stop: a flag one thread sets to stop a solve
// running on another.
Stop :: struct {
	requested: bool, // read and written atomically
}

// Options is loki_options in loki.h, field for field. size is the caller's
// size_of(loki_options), so the struct can grow: a later version can tell an
// older caller's smaller struct from its own and treat the missing fields as
// zero. Every other zero field means no limit, seed 0 or the default profile.
Options :: struct {
	size:             i32, // size_of(Options) as the caller knows it
	profile:          i32, // optimization only
	time_limit:       f64, // seconds for the whole call; 0 for none
	max_work:         f64, // deterministic seconds (see loki.deterministic_time); 0 for none
	max_conflicts:    i64, // for the whole call; 0 for none
	seed:             u64, // for LNS's random choices (optimization only)
	stop:             ^Stop, // nil for none
	initial_search:   i32, // only present after the original 48-byte layout
	prioritize_hints: i64, // skip the previous layout’s tail padding
}
#assert(size_of(Options) == 64)
#assert(offset_of(Options, prioritize_hints) == 56)
#assert(offset_of(Options, initial_search) == 48)
#assert(offset_of(Options, time_limit) == 8)
#assert(offset_of(Options, stop) == 40)

// OPTIONS_SIZES are the sizes loki_options has had; read_options takes any.
@(private)
OPTIONS_SIZES :: [?]i32{48, 56, 64}

// Search_Stats mirrors loki_search_stats in loki.h.
Search_Stats :: struct {
	first_solution_time, first_solution_work, deterministic_time: f64,
	first_objective, solutions, proven_goals:                     i64,
	conflicts, decisions, propagations, restarts:                 i64,
	lp_phase_choices, lns_tries, lns_improvements:                i64,
}
#assert(size_of(Search_Stats) == 104)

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
	forget_solution(h)
	delete(h.failed)
	delete(h.broken)
	if s, ok := &h.solver.?; ok {
		loki.solver_destroy(s)
	}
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
	return loki_solve_assuming(h, nil, 0, nil)
}

// loki_solve_opts is loki_solve within the limits of opts (nil for none). A
// limit or a stop ends it with UNKNOWN. Optimization settings do not apply. Errors:
// ERR_NULL for a nil h, ERR_ARGUMENT for bad options (see read_options).
@(export)
loki_solve_opts :: proc "c" (h: ^Handle, opts: ^Options) -> i32 {
	return loki_solve_assuming(h, nil, 0, opts)
}

// loki_solve_assuming is loki_solve_opts with lits[0..n-1] held true for this
// solve only. h keeps its solver from one solve to the next while the model
// stays the same, so what it learned carries over. On UNSAT, loki_failed and
// loki_broken_rule say which assumptions and rules to blame. Errors: those of
// loki_solve_opts and read_lits.
@(export)
loki_solve_assuming :: proc "c" (h: ^Handle, lits: [^]i32, n: i32, opts: ^Options) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	search: loki.Search
	if code := read_options(h, #procedure, opts, &search); code != OK {
		return code
	}
	assumptions, code := read_lits(h, #procedure, lits, n)
	if code != OK {
		return code
	}
	defer delete(assumptions)
	forget_solution(h)

	s := solver_for(h)
	result, solution := loki.model_solver_solve(
		&h.model,
		s,
		assumptions,
		context.allocator,
		&search,
	)
	#partial switch result {
	case .Sat:
		h.sat = true
		h.solution = solution
		return SAT
	case .Unsat:
		h.unsat = true
		for f in s.failed_assumptions {
			append(&h.failed, f)
			if name, is_rule := loki.model_rule_name(&h.model, f); is_rule {
				append(&h.broken, strings.clone_to_cstring(name))
			}
		}
		return UNSAT
	case:
		return UNKNOWN
	}
}

// solver_for returns h's kept solver, made anew if the model has changed
// since it was made.
@(private)
solver_for :: proc(h: ^Handle) -> ^loki.Solver {
	size := model_size(&h.model)
	if s, ok := &h.solver.?; ok {
		if size == h.solver_size {
			return s
		}
		loki.solver_destroy(s)
	}
	h.solver = loki.model_solver_make(&h.model)
	h.solver_size = size
	return &h.solver.?
}

@(private)
model_size :: proc(m: ^loki.Model) -> Model_Size {
	f := &m.formula
	return {
		vars = int(f.num_vars),
		clauses = len(f.clauses),
		linears = len(f.linears),
		int_domains = len(f.int_domains),
		int_lits = len(f.int_lits),
		int_linears = len(f.int_linears),
		int_maxes = len(f.int_maxes),
		hints = len(m.hints),
		int_hints = len(m.int_hints),
		rules = len(m.rules),
	}
}

// loki_failed returns 1 if lit is one of the assumptions the last solve, which
// said UNSAT, blames, and 0 if not. Errors: ERR_NULL, ERR_LITERAL,
// ERR_NO_SOLUTION if the last solve didn't say UNSAT.
@(export)
loki_failed :: proc "c" (h: ^Handle, lit: i32) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	l, ok := to_literal(h, lit)
	if !ok {
		return fail_literal(h, #procedure, lit)
	}
	if !h.unsat {
		return fail(h, ERR_NO_SOLUTION, #procedure, "the last solve didn't say UNSAT")
	}
	for f in h.failed {
		if f == l {
			return 1
		}
	}
	return 0
}

// loki_broken_rules returns how many rules the last solve, which said UNSAT,
// blames: loki_broken_rule reads their names. 0 means the model is UNSAT
// without any rule (or only the assumptions are to blame). Errors: ERR_NULL,
// ERR_NO_SOLUTION if the last solve didn't say UNSAT.
@(export)
loki_broken_rules :: proc "c" (h: ^Handle) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if !h.unsat {
		return fail(h, ERR_NO_SOLUTION, #procedure, "the last solve didn't say UNSAT")
	}
	return i32(len(h.broken))
}

// loki_broken_rule returns the name of broken rule i, from 0 up to
// loki_broken_rules. The string belongs to h and lasts until its next solve
// or change. On an error it returns nil: a nil h, an i out of range, or no
// UNSAT to explain (see loki_last_error).
@(export)
loki_broken_rule :: proc "c" (h: ^Handle, i: i32) -> cstring {
	context = capi_context()
	if h == nil {
		return nil
	}
	begin(h)
	if !h.unsat {
		fail(h, ERR_NO_SOLUTION, #procedure, "the last solve didn't say UNSAT")
		return nil
	}
	if i < 0 || int(i) >= len(h.broken) {
		fail(h, ERR_ARGUMENT, #procedure, "no broken rule %d of %d", i, len(h.broken))
		return nil
	}
	return h.broken[i]
}

// loki_begin_rule starts a rule called name and returns its label: the
// clauses and sums added until loki_end_rule hold only while the label is
// true, and every solve assumes it. When a solve says UNSAT, loki_broken_rule
// names the rules to blame. Errors: ERR_NULL (h or name); ERR_ARGUMENT if a
// rule is already open (they don't nest); ERR_LIMIT. h keeps a copy of name.
@(export)
loki_begin_rule :: proc "c" (h: ^Handle, name: cstring) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if name == nil {
		return fail(h, ERR_NULL, #procedure, "name is NULL")
	}
	if h.model.in_rule {
		return fail(h, ERR_ARGUMENT, #procedure, "a rule is already open: rules don't nest")
	}
	if !has_room(h, 1) {
		return fail(h, ERR_LIMIT, #procedure, "too many variables")
	}
	forget_solution(h)
	return to_dimacs(loki.begin_rule(&h.model, string(name)))
}

// loki_end_rule ends the rule loki_begin_rule started and returns OK.
// Errors: ERR_NULL, ERR_ARGUMENT if no rule is open.
@(export)
loki_end_rule :: proc "c" (h: ^Handle) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if !h.model.in_rule {
		return fail(h, ERR_ARGUMENT, #procedure, "no rule is open")
	}
	loki.end_rule(&h.model)
	return OK
}

// loki_add_hint suggests making lit true: the solves try it first. A hint is
// only a start, never a constraint, so the last solution stays. Errors:
// ERR_NULL, ERR_LITERAL.
@(export)
loki_add_hint :: proc "c" (h: ^Handle, lit: i32) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	l, ok := to_literal(h, lit)
	if !ok {
		return fail_literal(h, #procedure, lit)
	}
	loki.add_bool_hint(&h.model, l, true)
	return OK
}

// loki_add_int_hint suggests value for integer variable x. See loki_add_hint.
// Errors: ERR_NULL, ERR_INT_VAR.
@(export)
loki_add_int_hint :: proc "c" (h: ^Handle, x: i32, value: i64) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if !int_var_ok(h, x) {
		return fail_int_var(h, #procedure, x)
	}
	loki.add_int_hint(&h.model, loki.Int_Var(x), int(value))
	return OK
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
	if !h.sat {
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

// forget_solution drops what the last solve found: its solution, the goals'
// values, what is known about the optimum and how it was found, and the
// explanation of an UNSAT.
// After a change to the model they may be wrong.
@(private)
forget_solution :: proc(h: ^Handle) {
	delete(h.solution)
	h.sat = false
	h.solution = nil
	delete(h.costs)
	h.costs = nil
	h.optimal = false
	h.bound = nil
	h.final_bound = nil
	h.stats = nil
	h.unsat = false
	clear(&h.failed)
	for name in h.broken {
		delete(name)
	}
	clear(&h.broken)
}

// read_options turns opts into search's settings and returns OK. A nil opts
// leaves search as it is: no limits. Errors (ERR_ARGUMENT): a time_limit or
// max_work that is negative, not a number or LIMIT_MAX or more; a negative
// max_conflicts; an unknown profile or initial search mode.
@(private)
read_options :: proc(
	h: ^Handle,
	caller: string,
	opts: ^Options,
	search: ^loki.Search,
	goal_count: int = 0,
) -> i32 {
	if opts == nil {
		return OK
	}
	known := false
	for size in OPTIONS_SIZES {
		known ||= opts.size == size
	}
	if !known {
		return fail(
			h,
			ERR_ARGUMENT,
			caller,
			"options size %d is not sizeof(loki_options) (%d): set it, or use LOKI_OPTIONS_INIT",
			opts.size,
			size_of(Options),
		)
	}
	// Written so that NaN fails too.
	if !(opts.time_limit >= 0 && opts.time_limit < LIMIT_MAX) {
		return fail(
			h,
			ERR_ARGUMENT,
			caller,
			"time_limit %v is not 0 or more seconds below 1e9",
			opts.time_limit,
		)
	}
	if !(opts.max_work >= 0 && opts.max_work < LIMIT_MAX) {
		return fail(
			h,
			ERR_ARGUMENT,
			caller,
			"max_work %v is not 0 or more below 1e9",
			opts.max_work,
		)
	}
	if opts.max_conflicts < 0 {
		return fail(h, ERR_ARGUMENT, caller, "negative max_conflicts %d", opts.max_conflicts)
	}
	switch opts.profile {
	case PROFILE_DEFAULT, PROFILE_BINARY_TREE, PROFILE_BINARY_AUTO:
	case PROFILE_COVERAGE:
		loki.search_coverage_profile(search)
	case PROFILE_FULL_ROOT:
		search.presolve = true
		search.lp_root = .Full
	case PROFILE_BRANCH:
		loki.search_branch_profile(search, goal_count)
	case PROFILE_PARTITION:
		loki.search_partition_profile(search, goal_count)
	case PROFILE_ADAPTIVE, PROFILE_BOUNDS:
		loki.search_adaptive_profile(search, goal_count)
		if opts.profile == PROFILE_BOUNDS && goal_count > 0 {search.lp_bounds = .Adaptive}
	case:
		return fail(h, ERR_ARGUMENT, caller, "unknown profile %d", opts.profile)
	}
	if opts.size >= 56 {
		switch opts.initial_search {
		case INITIAL_DEFAULT:
		case INITIAL_COEFFICIENTS:
			search.initial_search = .Coefficients
		case INITIAL_RELAXATION:
			search.initial_search = .Relaxation
		case INITIAL_SELECTIVE:
			search.initial_search = .Selective
		case:
			return fail(h, ERR_ARGUMENT, caller, "unknown initial_search %d", opts.initial_search)
		}
	}

	if opts.size >= 64 {
		if opts.prioritize_hints != 0 && opts.prioritize_hints != 1 {
			return fail(h, ERR_ARGUMENT, caller, "prioritize_hints must be 0 or 1")
		}
		search.prioritize_hints = opts.prioritize_hints == 1
	}
	search.time_limit = time.Duration(opts.time_limit * f64(time.Second))
	search.max_deterministic_time = opts.max_work
	search.max_conflicts = int(opts.max_conflicts)
	search.seed = opts.seed
	if opts.stop != nil {
		search.stop = &opts.stop.requested
	}
	return OK
}

// loki_stop_new returns a new stop flag, not yet set, or nil if out of memory.
// Free it with loki_stop_free.
@(export)
loki_stop_new :: proc "c" () -> ^Stop {
	context = capi_context()
	return new(Stop)
}

// loki_stop_request sets s. Any thread may call it at any time: a solve whose
// options hold s stops soon after, and one that starts later stops at once.
// A nil s does nothing.
@(export)
loki_stop_request :: proc "c" (s: ^Stop) {
	if s != nil {
		intrinsics.atomic_store(&s.requested, true)
	}
}

// loki_stop_free frees s. No solve may still be using it. A nil s does nothing.
@(export)
loki_stop_free :: proc "c" (s: ^Stop) {
	context = capi_context()
	free(s)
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

// loki_add_max_equality requires target to equal the largest of vars.
@(export)
loki_add_max_equality :: proc "c" (h: ^Handle, target: i32, vars: [^]i32, n: i32) -> i32 {
	context = capi_context()
	return add_extreme_equality(h, #procedure, target, vars, n, true)
}

// loki_add_min_equality requires target to equal the smallest of vars.
@(export)
loki_add_min_equality :: proc "c" (h: ^Handle, target: i32, vars: [^]i32, n: i32) -> i32 {
	context = capi_context()
	return add_extreme_equality(h, #procedure, target, vars, n, false)
}

@(private)
add_extreme_equality :: proc(
	h: ^Handle,
	caller: string,
	target: i32,
	vars: [^]i32,
	n: i32,
	maximum: bool,
) -> i32 {
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if n == 0 {
		return fail(h, ERR_ARGUMENT, caller, "no variables")
	}
	if !int_var_ok(h, target) {
		return fail_int_var(h, caller, target)
	}
	xs, code := read_int_vars(h, caller, vars, n)
	if code != OK {
		return code
	}
	defer delete(xs)

	y := loki.Int_Var(target)
	if !loki.differences_fit(&h.model, y, xs) {
		return fail(h, ERR_OVERFLOW, caller, "numbers too large: see LOKI_SUM_LIMIT")
	}
	when !loki.LOKI_NATIVE_LIN_MAX {
		if !has_room(h, int(n)) {
			return fail(h, ERR_LIMIT, caller, "too many variables")
		}
	}

	forget_solution(h)
	if maximum {
		loki.add_max_equality(&h.model, y, xs)
	} else {
		loki.add_min_equality(&h.model, y, xs)
	}
	return OK
}

// loki_add_abs_equality requires target to equal the absolute value of x.
@(export)
loki_add_abs_equality :: proc "c" (h: ^Handle, target, x: i32) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if !int_var_ok(h, target) {
		return fail_int_var(h, #procedure, target)
	}
	if !int_var_ok(h, x) {
		return fail_int_var(h, #procedure, x)
	}
	y, input := loki.Int_Var(target), loki.Int_Var(x)
	if !loki.abs_equality_fits(&h.model, y, input) {
		return fail(h, ERR_OVERFLOW, #procedure, "numbers too large: see LOKI_SUM_LIMIT")
	}
	when !loki.LOKI_NATIVE_LIN_MAX {
		if !has_room(h, 1) {
			return fail(h, ERR_LIMIT, #procedure, "too many variables")
		}
	}

	forget_solution(h)
	loki.add_abs_equality(&h.model, y, input)
	return OK
}

// loki_add_mixed_linear compares the weights of the true lits plus the sum of
// coefs[i] * vars[i] with k. A nil weights or coefs means 1 for each term.
@(export)
loki_add_mixed_linear :: proc "c" (
	h: ^Handle,
	lits: [^]i32,
	weights: [^]i64,
	n_lits: i32,
	vars: [^]i32,
	coefs: [^]i64,
	n_vars: i32,
	op: i32,
	k: i64,
) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	ls, lit_code := read_lits(h, #procedure, lits, n_lits)
	if lit_code != OK {
		return lit_code
	}
	defer delete(ls)
	xs, var_code := read_int_vars(h, #procedure, vars, n_vars)
	if var_code != OK {
		return var_code
	}
	defer delete(xs)

	o, ok := to_op(op)
	if !ok {
		return fail(h, ERR_ARGUMENT, #procedure, "op %d is not LOKI_LE, LOKI_GE or LOKI_EQ", op)
	}
	w := transmute([]int)weights[:n_lits] if weights != nil else nil
	a := transmute([]int)coefs[:n_vars] if coefs != nil else nil
	if !loki.int_sum_fits(&h.model, ls, w, xs, a, int(k)) {
		return fail(h, ERR_OVERFLOW, #procedure, "numbers too large: see LOKI_SUM_LIMIT")
	}

	forget_solution(h)
	loki.add_mixed_linear(&h.model, ls, w, xs, a, o, int(k))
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
	if !h.sat {
		return fail(h, ERR_NO_SOLUTION, #procedure, "no solution to read")
	}

	v := loki.int_value(&h.model, loki.Int_Var(x), h.solution)
	value^ = i64(v)
	return OK
}

// optimize is every loki_minimize and loki_maximize: it minimizes the goals
// in priority order (loki.model_minimize_lex), or maximizes the one goal. A
// goal is the sum of weights[i] over the true lits[i], plus the sum of
// coefs[i] * vars[i]. On SAT the best solution is kept, with each goal's
// value for loki_goal_value. Errors: ERR_ARGUMENT for bad options or no goal;
// those of read_lits and read_int_vars; ERR_OVERFLOW if a goal doesn't fit
// (see loki.goal_fits); ERR_LIMIT if the integer variables the goals need
// wouldn't fit. Nothing changes on an error.
@(private)
optimize :: proc(
	h: ^Handle,
	caller: string,
	in_goals: []Goal,
	maximize: bool,
	opts: ^Options,
) -> i32 {
	search: loki.Search
	if code := read_options(h, caller, opts, &search, len(in_goals)); code != OK {
		return code
	}
	if len(in_goals) == 0 {
		return fail(h, ERR_ARGUMENT, caller, "no goals")
	}
	goals := make([]loki.Goal, len(in_goals))
	defer {
		for g in goals {
			delete(g.lits)
			delete(g.vars)
		}
		delete(goals)
	}
	for in_goal, i in in_goals {
		code: i32
		goals[i].lits, code = read_lits(h, caller, in_goal.lits, in_goal.n_lits)
		if code != OK {
			return code
		}
		goals[i].vars, code = read_int_vars(h, caller, in_goal.vars, in_goal.n_vars)
		if code != OK {
			return code
		}
		w, a := in_goal.weights, in_goal.coefs
		goals[i].weights = transmute([]int)(w[:in_goal.n_lits] if w != nil else nil)
		goals[i].coefs = transmute([]int)(a[:in_goal.n_vars] if a != nil else nil)
		if !loki.goal_fits(&h.model, goals[i]) {
			return fail(h, ERR_OVERFLOW, caller, "goal %d too large: see LOKI_SUM_LIMIT", i)
		}
	}
	if len(h.model.ints) + len(goals) > int(max(i32)) {
		return fail(h, ERR_LIMIT, caller, "too many integer variables")
	}

	forget_solution(h)
	result: loki.Result
	solution: []bool
	binary :=
		opts != nil && (opts.profile == PROFILE_BINARY_TREE || opts.profile == PROFILE_BINARY_AUTO)
	if binary && len(goals) == 1 && len(goals[0].vars) == 0 {
		goal := goals[0]
		// The tree minimizes. Keep all reported values in the caller's direction,
		// including bounds and the first incumbent when a limit is reached.
		neg: []int
		defer delete(neg)
		if maximize {
			neg = make([]int, len(goal.lits))
			for &w, i in neg {w = -(goal.weights[i] if goal.weights != nil else 1)}
			goal.weights = neg
		}
		value: int
		result, value, solution = loki.experimental_pb(
			&h.model,
			goal,
			&search,
			adaptive = opts.profile == PROFILE_BINARY_AUTO,
		)
		if maximize {
			value = -value
			search.bound = -search.bound
			search.first_objective = -search.first_objective
			if final, ok := search.final_bound.?; ok {search.final_bound = -final}
		}
		if result == .Sat {
			h.costs = make([]int, 1)
			h.costs[0] = value
		}
	} else if maximize {
		value: int
		result, value, solution = loki.model_maximize(
			&h.model,
			goals[0],
			context.allocator,
			&search,
		)
		if result == .Sat {
			h.costs = make([]int, 1)
			h.costs[0] = value
		}
	} else {
		result, h.costs, solution = loki.model_minimize_lex(
			&h.model,
			goals,
			context.allocator,
			&search,
		)
	}
	h.stats = Search_Stats {
		first_solution_time = time.duration_seconds(search.first_incumbent_time),
		first_solution_work = search.first_incumbent_work,
		deterministic_time  = search.deterministic_time,
		first_objective     = i64(search.first_objective),
		solutions           = i64(search.solutions),
		proven_goals        = i64(search.proven_goals),
		conflicts           = i64(search.conflicts),
		decisions           = i64(search.decisions),
		propagations        = i64(search.propagated),
		restarts            = i64(search.restarts),
		lp_phase_choices    = i64(search.lp_stats.phase_choices),
		lns_tries           = i64(search.lns_tries),
		lns_improvements    = i64(search.lns_improvements),
	}
	#partial switch result {
	case .Sat:
		h.sat = true
		h.solution = solution
		h.optimal = search.optimal
		h.bound = search.bound
		h.final_bound = search.final_bound
		return SAT
	case .Unsat:
		return UNSAT
	case:
		h.bound = search.bound
		return UNKNOWN
	}
}

// one_goal is the loki_goal for loki_minimize's and loki_maximize's arguments.
@(private)
one_goal :: proc "contextless" (
	lits: [^]i32,
	weights: [^]i64,
	n_lits: i32,
	vars: [^]i32,
	coefs: [^]i64,
	n_vars: i32,
) -> [1]Goal {
	return {
		{
			lits = lits,
			weights = weights,
			n_lits = n_lits,
			vars = vars,
			coefs = coefs,
			n_vars = n_vars,
		},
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
	return loki_minimize_opts(h, lits, weights, n_lits, vars, coefs, n_vars, nil)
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
	return loki_maximize_opts(h, lits, weights, n_lits, vars, coefs, n_vars, nil)
}

// loki_minimize_opts is loki_minimize within the limits and settings of opts
// (nil for none). A limit or a stop ends it with SAT and the best solution so
// far (loki_optimal says 0), or UNKNOWN if it found none. Errors: those of
// loki_minimize, ERR_ARGUMENT for bad options (see read_options).
@(export)
loki_minimize_opts :: proc "c" (
	h: ^Handle,
	lits: [^]i32,
	weights: [^]i64,
	n_lits: i32,
	vars: [^]i32,
	coefs: [^]i64,
	n_vars: i32,
	opts: ^Options,
) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	goal := one_goal(lits, weights, n_lits, vars, coefs, n_vars)
	return optimize(h, #procedure, goal[:], false, opts)
}

// loki_maximize_opts is loki_maximize with options. See loki_minimize_opts.
@(export)
loki_maximize_opts :: proc "c" (
	h: ^Handle,
	lits: [^]i32,
	weights: [^]i64,
	n_lits: i32,
	vars: [^]i32,
	coefs: [^]i64,
	n_vars: i32,
	opts: ^Options,
) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	goal := one_goal(lits, weights, n_lits, vars, coefs, n_vars)
	return optimize(h, #procedure, goal[:], true, opts)
}

// loki_minimize_lex minimizes goals[0..n-1] in priority order: goals[0]
// first, then goals[1] among the solutions where goals[0] is at its best, and
// so on. To maximize a goal, negate its weights and coefs. loki_goal_value
// reads each goal's value; loki_objective_value, loki_optimal and
// loki_objective_bound are about goals[0] (loki_optimal about all of them).
// Errors: those of loki_minimize_opts, ERR_NULL for a NULL goals with n > 0,
// ERR_COUNT for n < 0, ERR_ARGUMENT for n == 0. Each call adds one integer
// variable and one constraint per goal to h.
@(export)
loki_minimize_lex :: proc "c" (h: ^Handle, goals: [^]Goal, n: i32, opts: ^Options) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if n < 0 {
		return fail(h, ERR_COUNT, #procedure, "negative length %d", n)
	}
	if goals == nil && n > 0 {
		return fail(h, ERR_NULL, #procedure, "goals is NULL")
	}
	return optimize(h, #procedure, goals[:n], false, opts)
}

// loki_objective_value writes the objective of h's last solution to value and
// returns OK: after loki_minimize_lex, goals[0]'s. Errors: ERR_NULL (h or
// value); ERR_NO_SOLUTION unless the last solution came from an optimization.
@(export)
loki_objective_value :: proc "c" (h: ^Handle, value: ^i64) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	return goal_value(h, #procedure, 0, value)
}

// loki_goal_value writes goal k's value in h's last solution to value and
// returns OK. Goal 0 is the only one after loki_minimize and loki_maximize.
// Errors: ERR_NULL (h or value); ERR_NO_SOLUTION unless the last solution came
// from an optimization; ERR_ARGUMENT for a k it didn't have.
@(export)
loki_goal_value :: proc "c" (h: ^Handle, k: i32, value: ^i64) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	return goal_value(h, #procedure, k, value)
}

@(private)
goal_value :: proc(h: ^Handle, caller: string, k: i32, value: ^i64) -> i32 {
	if value == nil {
		return fail(h, ERR_NULL, caller, "value is NULL")
	}
	if h.costs == nil {
		return fail(h, ERR_NO_SOLUTION, caller, "no objective value: minimize or maximize first")
	}
	if k < 0 || int(k) >= len(h.costs) {
		return fail(h, ERR_ARGUMENT, caller, "no goal %d of %d", k, len(h.costs))
	}
	value^ = i64(h.costs[k])
	return OK
}

// loki_optimal returns 1 if the objective of h's last solution is proven the
// best, and 0 if a limit or a stop came first. Errors: ERR_NULL;
// ERR_NO_SOLUTION unless the last solution came from an optimization.
@(export)
loki_optimal :: proc "c" (h: ^Handle) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if h.costs == nil {
		return fail(
			h,
			ERR_NO_SOLUTION,
			#procedure,
			"no objective value: minimize or maximize first",
		)
	}
	return 1 if h.optimal else 0
}

// loki_objective_bound writes the best objective any solution could have to
// bound and returns OK: when minimizing, none costs less; when maximizing,
// none is worth more. It equals the objective value once that is optimal.
// Errors: ERR_NULL (h or bound); ERR_NO_SOLUTION unless the last call to
// change h was an optimization and it said SAT or UNKNOWN.
@(export)
loki_objective_bound :: proc "c" (h: ^Handle, bound: ^i64) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if bound == nil {
		return fail(h, ERR_NULL, #procedure, "bound is NULL")
	}
	b, ok := h.bound.?
	if !ok {
		return fail(h, ERR_NO_SOLUTION, #procedure, "no bound: minimize or maximize first")
	}
	bound^ = i64(b)
	return OK
}

// The last goal has a conditional bound only after pinning its predecessors.
@(export)
loki_final_bound :: proc "c" (h: ^Handle, bound: ^i64) -> i32 {
	context = capi_context()
	if h == nil {return ERR_NULL}
	begin(h)
	if bound == nil {return fail(h, ERR_NULL, #procedure, "bound is NULL")}
	b, ok := h.final_bound.?
	if !ok {return fail(h, ERR_NO_SOLUTION, #procedure, "no final ranked bound")}
	bound^ = i64(b)
	return OK
}

// Copy a snapshot to caller-owned storage. Check the size before writing.
@(export)
loki_get_search_stats :: proc "c" (h: ^Handle, stats: ^Search_Stats, size: i32) -> i32 {
	context = capi_context()
	if h == nil {return ERR_NULL}
	begin(h)
	if stats == nil {return fail(h, ERR_NULL, #procedure, "stats is NULL")}
	if size != size_of(Search_Stats) {
		return fail(h, ERR_ARGUMENT, #procedure, "unknown search stats size %d", size)
	}
	report, ok := h.stats.?
	if !ok {return fail(h, ERR_NO_SOLUTION, #procedure, "no optimization statistics")}
	stats^ = report
	return OK
}

// loki_first_solution_time writes to seconds how long the last optimization
// took to find its first solution, from when the solver started on it
// (presolve included, reading the arguments not), and returns OK. Errors:
// ERR_NULL (h or seconds); ERR_NO_SOLUTION unless the last solution came from
// an optimization.
@(export)
loki_first_solution_time :: proc "c" (h: ^Handle, seconds: ^f64) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if seconds == nil {
		return fail(h, ERR_NULL, #procedure, "seconds is NULL")
	}
	if h.costs == nil {
		return fail(h, ERR_NO_SOLUTION, #procedure, "no solution: minimize or maximize first")
	}
	seconds^ = h.stats.?.first_solution_time
	return OK
}

// loki_solution_count writes to count how many solutions the last
// optimization found, each better than the one before (at least 1), and
// returns OK. Errors: those of loki_first_solution_time.
@(export)
loki_solution_count :: proc "c" (h: ^Handle, count: ^i64) -> i32 {
	context = capi_context()
	if h == nil {
		return ERR_NULL
	}
	begin(h)
	if count == nil {
		return fail(h, ERR_NULL, #procedure, "count is NULL")
	}
	if h.costs == nil {
		return fail(h, ERR_NO_SOLUTION, #procedure, "no solution: minimize or maximize first")
	}
	count^ = h.stats.?.solutions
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
