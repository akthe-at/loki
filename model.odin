package loki

import "core:slice"
import "core:strings"

// AT_MOST_ONE_PAIRWISE_MAX is the largest group add_at_most_one encodes pairwise.
// Bigger groups use the sequential counter, which needs fewer clauses.
AT_MOST_ONE_PAIRWISE_MAX :: 10

// SUM_LIMIT bounds the numbers in a sum or an objective: the absolute values
// of all its weights (and, for integers, each coefficient times its
// variable's range), added up, must be at most SUM_LIMIT, and so must every
// value of an integer variable. Half of max(int) leaves room for every sum and
// difference loki works out from them.
SUM_LIMIT :: max(int) / 2

// sum_fits reports whether abs(k) plus the absolute values of n weights stays
// within SUM_LIMIT. weights may be nil, meaning a weight of 1 each. min(int)
// never fits: abs(min(int)) overflows back to min(int).
@(private)
sum_fits :: proc(weights: []int, n: int, k: int) -> bool {
	if k == min(int) || abs(k) > SUM_LIMIT {
		return false
	}
	total := abs(k)
	for i in 0 ..< n {
		w := weights[i] if weights != nil else 1
		if w == min(int) || abs(w) > SUM_LIMIT {
			return false
		}
		total += abs(w) // both at most SUM_LIMIT, so this can't overflow
		if total > SUM_LIMIT {
			return false
		}
	}
	return true
}

// Model owns the variables and constraints of a problem: Boolean and integer
// variables, clauses, sums, rules. Its zero value is an empty model.
Model :: struct {
	formula:  Formula,
	rules:    [dynamic]Rule, // in the order begin_rule made them
	in_rule:  bool, // between begin_rule and end_rule: new clauses belong to the last rule
	ints:     [dynamic]Int_Info, // indexed by Int_Var
	true_lit: Maybe(Literal), // made on first use by model_true
}

// new_bool_var creates a Boolean variable and returns its positive literal.
new_bool_var :: proc(m: ^Model) -> Literal {
	l := lit_pos(Var(m.formula.num_vars))
	m.formula.num_vars += 1
	return l
}

// add_clause adds a clause that requires at least one of lits to be true.
// The model copies the literals. An empty clause makes the model unsatisfiable.
// Inside a rule, the clause also gets the rule's ¬label, so it only binds while
// the rule is in force.
add_clause :: proc(m: ^Model, lits: ..Literal) {
	n := len(lits) + 1 if m.in_rule else len(lits)
	c := make([]Literal, n, clause_allocator(&m.formula))
	copy(c, lits)
	if m.in_rule {
		c[len(lits)] = lit_not(m.rules[len(m.rules) - 1].label)
	}
	append(&m.formula.clauses, c)
}


// add_at_most_one adds "at most one of lits is true".
// Up to AT_MOST_ONE_PAIRWISE_MAX literals it forbids every pair, with no extra variables.
// Above that it uses add_at_most(m, lits, 1), the sequential counter.
add_at_most_one :: proc(m: ^Model, lits: []Literal) {
	if len(lits) > AT_MOST_ONE_PAIRWISE_MAX {
		add_at_most(m, lits, 1)
		return
	}
	for l, i in lits {
		for j in i + 1 ..< len(lits) {
			add_clause(m, lit_not(lits[j]), lit_not(l))
		}
	}
}

// add_at_most adds "at most k of lits are true", using Sinz's sequential counter.
// It creates (n-1)*k auxiliary variables when 1 <= k < n. A negative k makes
// the model unsatisfiable.
add_at_most :: proc(m: ^Model, lits: []Literal, k: int) {
	n := len(lits)
	switch {
	case k < 0:
		add_clause(m)
		return
	case k >= n:
		return
	case k == 0:
		for l in lits {
			add_clause(m, lit_not(l))
		}
		return
	}

	// at_least returns the counter variable meaning "at least j+1 of `lits[0..i]` are true".
	// The counter variables are numbered consecutively from base, k per position.
	at_least :: proc(base: u32, k, i, j: int) -> Literal {
		return lit_pos(Var(base + u32(i * k + j)))
	}


	base := m.formula.num_vars
	for _ in 0 ..< (n - 1) * k {
		_ = new_bool_var(m)
	}

	// First literal: it alone makes the tally 1, never more.
	add_clause(m, lit_not(lits[0]), at_least(base, k, 0, 0))
	for j in 1 ..< k {
		add_clause(m, lit_not(at_least(base, k, 0, j)))
	}

	// Middle literals: update the tally, and forbid going past k.
	for i in 1 ..< n - 1 {
		// this one true -> tally >= 1
		add_clause(m, lit_not(lits[i]), at_least(base, k, i, 0))
		// tally >= 1 before -> still >= 1
		add_clause(m, lit_not(at_least(base, k, i - 1, 0)), at_least(base, k, i, 0))

		for j in 1 ..< k {
			// this one true and tally >= j before -> tally >= j+1
			add_clause(
				m,
				lit_not(lits[i]),
				lit_not(at_least(base, k, i - 1, j - 1)),
				at_least(base, k, i, j),
			)
			// tally >= j+1 before -> still >= j+1
			add_clause(m, lit_not(at_least(base, k, i - 1, j)), at_least(base, k, i, j))
		}

		// this one true and tally already k -> too many
		add_clause(m, lit_not(lits[i]), lit_not(at_least(base, k, i - 1, k - 1)))
	}

	// Last literal: only the "too many" check, since nothing reads its tally.
	add_clause(m, lit_not(lits[n - 1]), lit_not(at_least(base, k, n - 2, k - 1)))

}

// add_at_least adds "at least k of lits are true". k <= 0 adds nothing, and
// k > len(lits) makes the model unsatisfiable. It uses a sequential counter
// that counts up to k, with n*k auxiliary variables for n literals. (Counting
// the false ones up to n-k with add_at_most instead takes n*(n-k): for 25 of
// 365 days, 340 registers a day instead of 25.)
add_at_least :: proc(m: ^Model, lits: []Literal, k: int) {
	if k <= 0 {
		return
	}
	if k == 1 {
		add_clause(m, ..lits)
		return
	}

	n := len(lits)
	if k >= n {
		if k > n {
			add_clause(m)
			return
		}
		for l in lits {
			add_clause(m, l)
		}
		return
	}

	// reached(i, j): "at least j+1 of lits[0..i] are true", for j < k. Its
	// clauses only point down: reached(i, j) needs lits[i] or reached(i-1, j),
	// and reached(i-1, j-1) or reached(i-1, j). reached(n-1, k-1) must hold.
	reached :: proc(base: u32, k, i, j: int) -> Literal {
		return lit_pos(Var(base + u32(i * k + j)))
	}
	base := m.formula.num_vars
	for _ in 0 ..< n * k {
		_ = new_bool_var(m)
	}

	add_clause(m, lit_not(reached(base, k, 0, 0)), lits[0])
	for j in 1 ..< k {
		add_clause(m, lit_not(reached(base, k, 0, j)))
	}
	for i in 1 ..< n {
		for j in 0 ..< k {
			r := reached(base, k, i, j)
			before := reached(base, k, i - 1, j)
			add_clause(m, lit_not(r), before, lits[i])
			if j > 0 {
				add_clause(m, lit_not(r), before, reached(base, k, i - 1, j - 1))
			}
		}
	}
	add_clause(m, reached(base, k, n - 1, k - 1))
}

// add_exactly adds "exactly k of lits are true". A k below 0 or above len(lits)
// makes the model unsatisfiable.
add_exactly :: proc(m: ^Model, lits: []Literal, k: int) {
	add_at_most(m, lits, k)
	add_at_least(m, lits, k)
}

// add_exactly_one adds "exactly one of lits is true".
add_exactly_one :: proc(m: ^Model, lits: []Literal) {
	add_clause(m, ..lits)
	add_at_most_one(m, lits)
}

// add_counter adds a counter over lits and returns its outputs: out[j] is
// true whenever at least j + 1 of lits are true. The caller owns out.
@(private)
add_counter :: proc(
	m: ^Model,
	lits: []Literal,
	allocator := context.allocator,
) -> (
	out: []Literal,
) {
	prev: []Literal // prev[j]: at least j+1 of the literals before x are true
	for x, i in lits {
		row := make([]Literal, i + 1, allocator)
		// a new variable for every entry of row
		// x alone: x -> row[0]
		row[0] = new_bool_var(m)
		add_clause(m, lit_not(x), row[0])
		for p, j in prev {
			// x and p -> row[j+1]
			row[j + 1] = new_bool_var(m)
			add_clause(m, lit_not(x), lit_not(p), row[j + 1])
			// p alone -> row[j]
			add_clause(m, lit_not(p), row[j])
		}
		delete(prev, allocator)
		prev = row
	}
	return prev
}

// Goal is one objective: the sum of weights[i] over the lits[i] that are true.
// weights may be nil, meaning a weight of 1 each; a negative weight rewards a
// true literal.
Goal :: struct {
	lits:    []Literal,
	weights: []int,
}

// Goal_Counter is a goal turned into clauses: its literals as copies, one per
// unit of weight, and a counter over them. The cost is offset + the number of
// true copies.
@(private)
Goal_Counter :: struct {
	copies:   [dynamic]Literal,
	offset:   int,
	at_least: []Literal, // at_least[j]: at least j+1 copies are true
}


// goal_counter_make adds the counter for g to m. The caller frees it with
// goal_counter_destroy.
@(private)
goal_counter_make :: proc(
	m: ^Model,
	g: Goal,
	allocator := context.allocator,
) -> (
	gc: Goal_Counter,
) {
	gc.copies = make([dynamic]Literal, allocator)

	for x, i in g.lits {
		w := g.weights[i] if g.weights != nil else 1
		l := x
		if w < 0 {
			gc.offset += w
			l = lit_not(x)
			w = -w
		}
		for _ in 0 ..< w {
			append(&gc.copies, l)
		}
	}

	gc.at_least = add_counter(m, gc.copies[:], allocator)

	return gc
}

// goal_counter_destroy frees the copies and counter outputs of gc.
@(private)
goal_counter_destroy :: proc(gc: ^Goal_Counter, allocator := context.allocator) {
	delete(gc.copies)
	delete(gc.at_least, allocator)
}

// count_true counts how many of gc's copies are true in a solution.
@(private)
count_true :: proc(gc: Goal_Counter, solution: []bool) -> int {
	counter := 0
	for l in gc.copies {
		if lit_is_true(l, solution) {
			counter += 1
		}
	}

	return counter
}

// model_minimize_lex minimizes several goals in priority order: goals[0]
// first, then goals[1] among the solutions where goals[0] is at its optimum,
// and so on. It adds a counter for each goal to m, so m grows with every call.
// It uses one solver, and holds each finished goal at its optimum with an
// assumption. It panics if a goal's weights don't fit (see SUM_LIMIT). On .Sat, costs[k] is goal k's cost and solution[v] the value of
// variable v; the caller owns both and frees them with delete. On .Unsat, m
// has no solution at all.
model_minimize_lex :: proc(
	m: ^Model,
	goals: []Goal,
	allocator := context.allocator,
) -> (
	result: Result,
	costs: []int,
	solution: []bool,
) {
	for g in goals {
		if !sum_fits(g.weights, len(g.lits), 0) {
			panic("loki: objective weights too large: see SUM_LIMIT")
		}
	}
	counters := make([]Goal_Counter, len(goals))
	for g, i in goals {
		counters[i] = goal_counter_make(m, g)
	}
	defer {
		for &gc in counters {
			goal_counter_destroy(&gc)
		}
		delete(counters)
	}

	fixed: [dynamic]Literal
	for r in m.rules {
		append(&fixed, r.label)
	}
	defer delete(fixed)

	snap := snapshot_make(m)
	defer snapshot_destroy(&snap)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)

	result = solve_with_assumptions(&s, fixed[:])
	if result != .Sat {
		return
	}
	snapshot_save(&s, &snap)

	for gc in counters {
		for {
			count := count_true(gc, snap.bools)
			if count == 0 {
				break
			}
			append(&fixed, lit_not(gc.at_least[count - 1]))
			r := solve_with_assumptions(&s, fixed[:])
			pop(&fixed)

			if r != .Sat {
				break
			}
			snapshot_save(&s, &snap)
			// The bound allows fewer than count true copies, so every Sat round
			// lowers the cost. If it didn't, the loop would never end.
			ensure(
				count_true(gc, snap.bools) < count,
				"loki: internal error: the cost bound didn't lower the cost",
			)
		}

		count := count_true(gc, snap.bools)
		if count < len(gc.at_least) {
			append(&fixed, lit_not(gc.at_least[count]))
		}
	}

	costs = make([]int, len(counters), allocator)
	for gc, k in counters {
		costs[k] = gc.offset + count_true(gc, snap.bools)
	}
	solution = model_solution(m, snap, allocator)
	return result, costs, solution
}

// model_minimize finds a solution of m with the smallest cost, the sum of
// weights[i] over the lits[i] that are true, and proves that none is smaller.
// weights may be nil, meaning a weight of 1 each; a negative weight rewards a
// true literal. It panics if the weights don't fit (see SUM_LIMIT). It is
// model_minimize_lex with one goal. On .Sat, cost is the optimum and
// solution[v] the value of variable v; the caller owns solution and frees it
// with delete. On .Unsat, m has no solution at all.
model_minimize :: proc(
	m: ^Model,
	lits: []Literal,
	weights: []int = nil,
	allocator := context.allocator,
) -> (
	result: Result,
	cost: int,
	solution: []bool,
) {

	goals := [1]Goal{{lits, weights}}
	costs: []int

	result, costs, solution = model_minimize_lex(m, goals[:], allocator)
	defer delete(costs, allocator)
	if result == .Sat {
		cost = costs[0]
	}

	return result, cost, solution
}

// model_maximize is model_minimize for the largest sum of weights[i] over the
// true lits[i]. It minimizes the negated weights and returns the sum itself.
// It panics if the weights don't fit (see SUM_LIMIT), before it allocates
// anything: a panic skips deferred frees.
model_maximize :: proc(
	m: ^Model,
	lits: []Literal,
	weights: []int = nil,
	allocator := context.allocator,
) -> (
	result: Result,
	value: int,
	solution: []bool,
) {
	if !sum_fits(weights, len(lits), 0) {
		panic("loki: objective weights too large: see SUM_LIMIT")
	}
	neg := make([]int, len(lits))
	defer delete(neg)
	for _, i in lits {
		neg[i] = -(weights[i] if weights != nil else 1)
	}
	cost: int
	result, cost, solution = model_minimize(m, lits, neg, allocator)
	return result, -cost, solution
}

// Rule is a named group of constraints. Every clause added between
// begin_rule and end_rule gets ¬label added to it, so the clauses only bind
// when label is true. The solve procs assume every label.
Rule :: struct {
	name:  string,
	label: Literal,
}

// begin_rule starts a rule called name: the clauses added until end_rule
// belong to it. It returns the rule's label. Rules don't nest. m keeps its
// own copy of name.
begin_rule :: proc(m: ^Model, name: string) -> Literal {
	if m.in_rule {
		panic("loki: begin_rule: rules don't nest")
	}
	m.in_rule = true
	l := new_bool_var(m)
	append(&m.rules, Rule{label = l})
	m.rules[len(m.rules) - 1].name = strings.clone(name, m.rules.allocator)
	return l
}

// end_rule ends the rule begin_rule started.
end_rule :: proc(m: ^Model) {
	if !m.in_rule {
		panic("loki: end_rule without begin_rule")
	}
	m.in_rule = false
}

// model_explain solves m with every rule in force, once, and returns what
// model_solve does plus the rules to blame. On .Sat, solution[v] gives the
// value of variable v and broken is nil. On .Unsat, solution is nil and broken
// names rules that can't all hold together; it is empty when m is Unsat even
// with no rules. The caller frees both slices with delete. The names belong to
// m, so they must not be used after model_destroy.
model_explain :: proc(
	m: ^Model,
	allocator := context.allocator,
) -> (
	result: Result,
	solution: []bool,
	broken: []string,
) {

	s := solver_make(&m.formula)
	defer solver_destroy(&s)

	labels := make([]Literal, len(m.rules))
	defer delete(labels)
	for r, i in m.rules {
		labels[i] = r.label
	}

	result = solve_with_assumptions(&s, labels)
	if result == .Sat {
		solution = solve_solution(m, &s, allocator)
		return
	}
	if result != .Unsat {
		return
	}

	// the failed labels, as rule names
	broken = make([]string, len(s.failed_assumptions), allocator)
	for f, i in s.failed_assumptions {
		for r in m.rules {
			if r.label == f {
				broken[i] = r.name
				break
			}
		}
	}

	return result, solution, broken
}

// solve_solution is the solution s found for m, as model_solution makes it.
@(private)
solve_solution :: proc(m: ^Model, s: ^Solver, allocator := context.allocator) -> []bool {
	snap := snapshot_make(m)
	defer snapshot_destroy(&snap)
	snapshot_save(s, &snap)
	return model_solution(m, snap, allocator)
}

// model_destroy frees the storage owned by m.
model_destroy :: proc(m: ^Model) {
	for x in m.ints {
		delete(x.lits)
	}
	delete(m.ints)
	formula_destroy(&m.formula)
	for r in m.rules {
		delete(r.name, m.rules.allocator)
	}
	delete(m.rules)
}

// model_solve solves m with every rule in force. The formula is left unchanged.
// On .Sat, solution[v] gives the value of variable v (zero-based).
// The caller owns the solution and frees it with delete.
model_solve :: proc(
	m: ^Model,
	allocator := context.allocator,
) -> (
	result: Result,
	solution: []bool,
) {

	s := solver_make(&m.formula)
	defer solver_destroy(&s)

	labels := make([]Literal, len(m.rules))
	defer delete(labels)
	for r, i in m.rules {
		labels[i] = r.label
	}

	result = solve_with_assumptions(&s, labels)
	if result == .Sat {
		solution = solve_solution(m, &s, allocator)
	}
	return result, solution
}

// Linear_Op is how add_linear compares the sum with k.
Linear_Op :: enum {
	Le, // at most k
	Ge, // at least k
	Eq, // exactly k
}

// add_linear adds "the weights of the true lits add up to (op) k": at most k
// for .Le, at least k for .Ge, exactly k for .Eq. weights may be nil, meaning a
// weight of 1 each; any weight may be negative. The constraint only binds while
// every enforcement literal is true (inside a rule, the rule's label is added
// to them). The model copies lits, weights and enforcement. It panics if abs(k)
// plus every abs(weight) adds up past SUM_LIMIT.
add_linear :: proc(
	m: ^Model,
	lits: []Literal,
	weights: []int,
	op: Linear_Op,
	k: int,
	enforcement: []Literal = nil,
) {
	assert(weights == nil || len(weights) == len(lits), "loki: add_linear: one weight per literal")
	if !sum_fits(weights, len(lits), k) {
		panic("loki: add_linear: weights or k too large: see SUM_LIMIT")
	}

	switch op {
	case .Le:
		add_linear_le(m, lits, weights, 1, k, enforcement)
	case .Ge:
		add_linear_le(m, lits, weights, -1, -k, enforcement)
	case .Eq:
		add_linear_le(m, lits, weights, 1, k, enforcement)
		add_linear_le(m, lits, weights, -1, -k, enforcement)
	}
}

// Linear_Term is one weight on one literal, while add_linear_le normalizes.
@(private)
Linear_Term :: struct {
	lit:    Literal,
	weight: int,
}

// add_linear_le normalizes "sum of sign * weights[i] over the true lits[i] <= k"
// and appends it to m.formula.linears, unless it can never be broken.
@(private)
add_linear_le :: proc(
	m: ^Model,
	lits: []Literal,
	weights: []int,
	sign: int,
	k: int,
	enforcement: []Literal,
) {
	k := k

	// 1. Every term on its positive literal: w * ¬x is w - w * x.
	terms := make([dynamic]Linear_Term, 0, len(lits))
	defer delete(terms)

	for l, i in lits {
		w := sign * (weights[i] if weights != nil else 1)
		if lit_is_neg(l) {
			k -= w
			append(&terms, Linear_Term{lit_not(l), -w})
		} else {
			append(&terms, Linear_Term{l, w})
		}
	}

	// 2. Merge terms on the same variable: sort by lit, add up neighbours.
	slice.sort_by(terms[:], proc(a, b: Linear_Term) -> bool {return a.lit < b.lit})
	j := 0
	for t in terms {
		if j > 0 && terms[j - 1].lit == t.lit {
			terms[j - 1].weight += t.weight
		} else {
			terms[j] = t
			j += 1
		}
	}
	resize(&terms, j)

	// 3. Negative weights flip: -w * x is w * ¬x - w. Zero weights go.
	//    Add up the kept weights into total as you go.
	j = 0
	total := 0
	for t in terms {
		switch {
		case t.weight > 0:
			terms[j] = t
		case t.weight < 0:
			k -= t.weight
			terms[j] = Linear_Term{lit_not(t.lit), -t.weight}
		case:
			continue
		}
		total += terms[j].weight
		j += 1
	}
	resize(&terms, j)

	// 4. Even with every literal true it fits: nothing to add.
	if total <= k {
		return
	}

	// 5. Largest weight first; stable, so equal weights stay in lit order.
	slice.stable_sort_by(terms[:], proc(a, b: Linear_Term) -> bool {return a.weight > b.weight})

	// 6. Copy into a Linear and append it.
	allocator := clause_allocator(&m.formula)
	c := Linear {
		lits        = make([]Literal, len(terms), allocator),
		weights     = make([]int, len(terms), allocator),
		k           = k,
		enforcement = make([]Literal, len(enforcement) + (1 if m.in_rule else 0), allocator),
	}
	for t, i in terms {
		c.lits[i] = t.lit
		c.weights[i] = t.weight
	}
	copy(c.enforcement, enforcement)
	if m.in_rule {
		c.enforcement[len(enforcement)] = m.rules[len(m.rules) - 1].label
	}
	append(&m.formula.linears, c)
}
