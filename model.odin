package loki

import "base:intrinsics"
import "base:runtime"
import "core:slice"
import "core:strings"
import "core:time"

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
	formula:   Formula,
	rules:     [dynamic]Rule, // in the order begin_rule made them
	in_rule:   bool, // between begin_rule and end_rule: new clauses belong to the last rule
	ints:      [dynamic]Int_Info, // indexed by Int_Var
	true_lit:  Maybe(Literal), // made on first use by model_true
	hints:     [dynamic]Literal, // add_hint: literals to try true first
	int_hints: [dynamic]Int_Hint, // add_hint: values to try first
}

// Int_Hint is a value to try first for an integer variable.
Int_Hint :: struct {
	x:     Int_Var,
	value: int,
}

// add_hint suggests a value for a variable, CP-SAT's AddHint: the solve
// procs try it first. A hint is only a start: the solver keeps any value the
// constraints need, and a solution that breaks every hint is still a
// solution. A whole hinted solution is usually found again at once, so a
// known good answer (yesterday's roster) is a cheap starting point.
add_hint :: proc {
	add_bool_hint,
	add_int_hint,
}

// add_bool_hint suggests value for the variable of x (true makes x true).
add_bool_hint :: proc(m: ^Model, x: Literal, value: bool) {
	append(&m.hints, x if value else lit_not(x))
}

// add_int_hint suggests value for x.
add_int_hint :: proc(m: ^Model, x: Int_Var, value: int) {
	append(&m.int_hints, Int_Hint{x, value})
}

// hints_apply sets s's phases from m's hints. A later hint for the same
// variable wins. An integer's hint also sets the literals the model has made
// about it to agree, or one of them, tried first, would pick x's value
// instead: solver_set_int_phase does the bound literals [x >= v] (from int_ge
// and int_le), and this the literals [x == v] from int_eq.
@(private)
hints_apply :: proc(m: ^Model, s: ^Solver) {
	for l in m.hints {
		solver_set_phase(s, l)
	}
	for h in m.int_hints {
		solver_set_int_phase(s, h.x, h.value)
		for vl in m.ints[h.x].eqs {
			solver_set_phase(s, vl.lit if vl.value == h.value else lit_not(vl.lit))
		}
	}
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

// Goal is one objective, CP-SAT's linear expression: the sum of weights[i]
// over the lits[i] that are true, plus the sum of coefs[i] * vars[i]. weights
// (or coefs) may be nil, meaning 1 each; a negative weight rewards a true
// literal. Give the fields by name: Goal{lits = x}, Goal{vars = v, coefs = c}.
Goal :: struct {
	lits:    []Literal,
	weights: []int,
	vars:    []Int_Var,
	coefs:   []int,
}

// Goal_Bound is a goal as a constraint, "cost - low <= slack", where slack is
// an integer variable from 0 to span the goal made for itself. A round
// assumes a bound literal on slack, so the solver never changes between
// rounds; the solver makes that literal when it's asked for.
@(private)
Goal_Bound :: struct {
	slack:         Int_Var,
	low:           int, // the smallest cost there could be
	span:          int, // the largest cost there could be, minus low
	weighted_bool: bool, // Boolean goal with unequal nonzero weight magnitudes
}

// goal_range returns the smallest cost g could have and how far above it the
// costs reach, in i128: goal_fits uses it to check that they fit an int.
@(private)
goal_range :: proc(m: ^Model, g: Goal) -> (low, span: i128, weighted_bool: bool) {
	// Classify weights in the existing pass so an inactive policy costs no extra scan.
	magnitude: i128
	for i in 0 ..< len(g.lits) {
		w := i128(g.weights[i] if g.weights != nil else 1)
		low += min(w, 0)
		span += abs(w)
		if w != 0 {
			weighted_bool ||= magnitude != 0 && magnitude != abs(w)
			magnitude = abs(w)
		}
	}
	weighted_bool &&= len(g.vars) == 0
	for x, i in g.vars {
		a := i128(g.coefs[i] if g.coefs != nil else 1)
		d := m.formula.int_domains[x]
		lo, hi := i128(dom_min(d)), i128(dom_max(d))
		low += min(a * lo, a * hi)
		span += abs(a) * (hi - lo)
	}
	return low, span, weighted_bool
}

// goal_fits reports whether g's costs span at most SUM_LIMIT / 4 and its
// constant part (each coef times its smallest value) stays within SUM_LIMIT at
// every step, so the bound constraint fits the solver's arithmetic (see
// int_sum_fits). Worked out in i128, and allocates nothing.
goal_fits :: proc(m: ^Model, g: Goal) -> bool {
	limit := i128(SUM_LIMIT)
	constant: i128
	for x, i in g.vars {
		a := i128(g.coefs[i] if g.coefs != nil else 1)
		constant += a * i128(dom_min(m.formula.int_domains[x]))
		if abs(constant) > limit {
			return false
		}
	}
	_, span, _ := goal_range(m, g)
	return span <= limit / 4
}

// goal_bound_make adds g's bound constraint to m (outside any rule): the
// weights of the true lits plus the integer terms, minus slack, at most low.
@(private)
goal_bound_make :: proc(m: ^Model, g: Goal) -> (gb: Goal_Bound) {
	low, span, weighted := goal_range(m, g)
	gb.weighted_bool = weighted
	gb.low, gb.span = int(low), int(span)
	domain := make([]Interval, 1, clause_allocator(&m.formula))
	domain[0] = {0, gb.span}
	gb.slack = int_var_make(m, domain)

	vars := make([]Int_Var, len(g.vars) + 1)
	coefs := make([]int, len(g.vars) + 1)
	defer delete(vars)
	defer delete(coefs)
	copy(vars, g.vars)
	for i in 0 ..< len(g.vars) {
		coefs[i] = g.coefs[i] if g.coefs != nil else 1
	}
	vars[len(g.vars)] = gb.slack
	coefs[len(g.vars)] = -1
	assert(
		int_sum_fits(m, g.lits, g.weights, vars, coefs, gb.low),
		"loki: internal error: a goal that fits has a bound that doesn't",
	)

	in_rule := m.in_rule
	m.in_rule = false
	add_int_sum(m, g.lits, g.weights, vars, coefs, .Le, gb.low, nil)
	m.in_rule = in_rule
	return gb
}

// goal_cost is g's cost in a solution.
@(private)
goal_cost :: proc(g: Goal, snap: Snapshot) -> int {
	cost := 0
	for l, i in g.lits {
		if lit_is_true(l, snap.bools) {
			cost += g.weights[i] if g.weights != nil else 1
		}
	}
	for x, i in g.vars {
		cost += (g.coefs[i] if g.coefs != nil else 1) * snap.ints[x]
	}
	return cost
}

// assume_at_most appends the assumption that holds gb's cost to at most cost,
// slack <= cost - low, unless it holds anyway. It returns false if it can't
// hold at all. It returns the solver to level 0 (see solver_bound_lit).
@(private)
assume_at_most :: proc(
	s: ^Solver,
	gb: Goal_Bound,
	cost: int,
	assumptions: ^[dynamic]Literal,
) -> bool {
	l, fixed := solver_bound_lit(s, gb.slack, cost - gb.low + 1)
	switch fixed {
	case .True:
		return false // slack is at least cost - low + 1 in every solution
	case .False:
		return true // slack never gets there: nothing to assume
	case .Undef:
		append(assumptions, lit_not(l))
	}
	return true
}

LP_Stats :: struct {
	setup_time, root_time:   time.Duration,
	setup_work, root_work:   f64,
	root_calls, root_prunes: int, // root LP calls and those producing certified deductions
	root_rows, root_waiting: int, // loaded and pending rows at last root LP return
	phase_choices:           int, // Boolean decisions guided by an LP value away from 1/2
}

// Search holds the limits for one model_minimize, model_maximize or
// model_minimize_lex call, and what the call reports back (CP-SAT's
// parameters and response). Its zero value means no limits and the solver's
// own settings. A call that hits a limit after finding a solution still
// returns .Sat with the best solution so far, and leaves optimal false.
// Repair is available for a single coverage objective (minimize the negative
// sum of positive Booleans), with no user integers, rules or conflict limit.
Search :: struct {
	binary_search:                  Binary_Search, // optional solver selection for one Boolean objective
	// Try hinted Booleans in first-occurrence order until the first conflict
	// or solution. Only the variable order changes. Saved and LP phases still
	// apply. Each model_solver_solve call gets a fresh pass.
	prioritize_hints:               bool,
	initial_search:                 Initial_Search,
	// Optional trace of free decisions through the first solution only.
	on_initial_decision:            proc(data: rawptr, choice: Literal, saved, from_lp: bool),
	restarts, propagated:           int, // main solver only
	// Settings
	time_limit:                     time.Duration, // for the whole call; 0 for none
	max_conflicts:                  int, // for the whole call; 0 for none
	max_deterministic_time:         f64, // for the whole call (see deterministic_time); 0 for none
	stop:                           ^bool, // set to true (from any thread) to stop; read atomically
	linearization_level:            Maybe(int), // nil keeps the solver's default (see Solver)
	presolve:                       bool, // simplify the formula before constructing the search solver
	repair_budget:                  f64, // deterministic work for one attempt at a one-slot gap; 0 disables
	repair_require_tightened_bound: bool, // repair only after propagation improves the objective bound
	repair_trivial_bound_budget:    f64, // optional cap on repair work at the trivial bound; 0 keeps the full budget
	lp_branch_budget:               f64, // work for fractional branching on a final weighted Boolean goal
	partition_budget:               f64, // work for one first-goal probe of disjoint at-most-one choices, 0 disables
	lp_bounds:                      LP_Bounds, // optional objective relaxation policy
	lp_phase:                       bool, // Booleans tried first at the LP's values (see Solver.lp_phase)
	lp_root:                        LP_Root_Policy, // how the LP runs at level 0 (see LP_Root_Policy)
	on_solution:                    proc(data: rawptr, costs: []int), // called with each better solution's costs
	data:                           rawptr, // passed to on_solution
	lns_tuning:                     Lns_Tuning,
	lns_final_only:                 bool, // restrict keep_size and repeat to the last priority
	lns_keep_size:                  bool, // keep the selector's size after an improvement
	lns_repeat:                     bool, // give a successful portfolio selector one extra draw
	lns_only:                       Maybe(Neighbourhood), // nil rotates the three built-in selectors
	lns_groups:                     [][]Var, // borrowed for .Groups, original Boolean IDs. Invalid and non-fixable IDs are ignored.
	on_lns_round:                   proc(data: rawptr, round: Lns_Round),
	no_lns:                         bool, // turns large neighbourhood search off (see lns.odin)
	seed:                           u64, // for LNS's random choices; 0 picks a fixed one

	// Report
	final_bound:                    Maybe(int), // bound on the last ranked cost once all earlier goals are proved
	proven_goals:                   int, // length of the proved prefix, even on interruption
	lp_stats:                       LP_Stats, // main optimization solver only
	presolve_report:                Presolve_Report,
	repair_report:                  Repair_Report,
	lp_time:                        time.Duration,
	first_incumbent_time:           time.Duration,
	first_incumbent_work:           f64,
	first_objective:                int, // first solution on goals[0], in the caller’s direction
	optimal:                        bool, // the costs are proven best
	bound:                          int, // no solution beats this on goals[0]: none costs less (model_maximize: is worth more)
	solutions:                      int, // the solutions found, each better than the one before
	conflicts:                      int, // over the whole call
	deterministic_time:             f64, // over the whole call
	decisions:                      int,
	lns_reused, lns_main_reused:    int, // diagnostic propagations from interrupted rounds
	lp_work:                        f64,
	lns_build_time:                 time.Duration,
	lns_tries:                      int, // LNS neighbourhoods searched
	lns_improvements:               int, // LNS tries that found a better solution
	lns_deterministic_time:         f64, // the part of deterministic_time LNS tries took
}

// search_coverage_profile turns on the coverage optimization profile: presolve,
// level-2 linearization, a full root LP, LP-guided Boolean decisions and two
// work units of exact repair for one-slot gaps. The CLI's --opt-profile
// coverage and the C API's LOKI_PROFILE_COVERAGE both use it.
search_coverage_profile :: proc(search: ^Search) {
	search.presolve = true
	search.linearization_level = 2
	search.lp_root = .Full
	search.lp_phase = true
	search.repair_budget = 2
}

// search_adaptive_profile configures initial guidance and final-priority LNS.
search_adaptive_profile :: proc(search: ^Search, goal_count: int) {
	if goal_count <= 0 {return}
	search.initial_search = .Selective
	search.lns_final_only, search.lns_keep_size, search.lns_repeat = true, true, true
	search.lns_tuning.short = true
	if goal_count > 1 {
		search.initial_search = .Relaxation
		search.presolve = true
		search.lp_root = .Full
		search.lns_tuning.start_fraction = 0.5
		search.lns_tuning.free_integers = true
		search.lns_tuning.alternatives = true
		search.lns_tuning.relaxation = true
	}
}

// model_minimize_lex minimizes several goals in priority order: goals[0]
// first, then goals[1] among the solutions where goals[0] is at its optimum,
// and so on. Ordinary search adds one constraint and one integer variable
// per goal to m, so m grows with every such call. It uses one solver: each round assumes an
// upper bound on the cost (below the best so far), and a finished goal is held
// at its optimum the same way. With LNS on (the default; see Search and
// lns.odin), tries that free part of the model take turns with the main
// search.
// It panics if a goal doesn't fit (see SUM_LIMIT; a goal's costs may span
// SUM_LIMIT / 4). On .Sat, costs[k] is goal k's cost and solution[v] the value
// of variable v; the caller owns both and frees them with delete. On .Unsat, m
// has no solution at all. search, if given, sets limits and gets the report;
// a limit can end the call with .Sat and search.optimal false, or with
// .Unknown if no solution was found in time.
model_minimize_lex :: proc(
	m: ^Model,
	goals: []Goal,
	allocator := context.allocator,
	search: ^Search = nil,
) -> (
	result: Result,
	costs: []int,
	solution: []bool,
) {
	return minimize_lex(m, goals, 1, search, allocator, time.tick_now())
}

// minimize_lex is model_minimize_lex. sign is -1 for model_maximize, whose
// goals come negated: it turns the costs that on_solution and search.bound
// report back into values. The time limit counts from start, when the
// caller was entered, so it covers everything the call does.
@(private)
minimize_lex :: proc(
	m: ^Model,
	goals: []Goal,
	sign: int,
	search: ^Search,
	allocator: runtime.Allocator,
	start: time.Tick,
) -> (
	result: Result,
	costs: []int,
	solution: []bool,
) {
	for g in goals {
		if !goal_fits(m, g) {
			panic("loki: objective weights too large: see SUM_LIMIT")
		}
	}
	none: Search
	search := search if search != nil else &none
	search.restarts, search.propagated = 0, 0
	search.repair_report = {}
	search.proven_goals, search.lp_stats = 0, {}
	search.final_bound = nil
	search.optimal, search.bound, search.solutions = false, 0, 0
	search.conflicts, search.deterministic_time = 0, 0
	search.presolve_report, search.lp_time = {}, 0
	search.first_incumbent_time, search.first_incumbent_work, search.first_objective = 0, 0, 0

	search.decisions, search.lns_build_time = 0, 0
	search.lns_reused, search.lns_main_reused, search.lp_work = 0, 0, 0
	search.lns_tries, search.lns_improvements, search.lns_deterministic_time = 0, 0, 0

	m := m
	clausal: Model
	direct := false
	defer if direct {model_destroy(&clausal)}
	if len(goals) == 1 && search.binary_search != .Default {
		route, status, cost, bits := pb_try(m, goals[0], search, sign, allocator, start)
		if route == .Solved {
			if status == .Sat {
				costs = make([]int, 1, allocator)
				costs[0] = cost
			}
			return status, costs, bits
		}
		direct = route == .Direct
		if direct {
			clausal = pb_clausal_model(m)
			m = &clausal
		}
	}

	bounds := make([]Goal_Bound, len(goals))
	defer delete(bounds)
	int_cons := len(m.formula.int_linears)
	for g, i in goals {
		bounds[i] = goal_bound_make(m, g)
	}

	fixed: [dynamic]Literal
	for r in m.rules {
		append(&fixed, r.label)
	}
	defer delete(fixed)

	// Stopped or out of time already: don't build a solver.
	if search.stop != nil && intrinsics.atomic_load(search.stop) ||
	   search.time_limit > 0 && time.tick_since(start) >= search.time_limit {
		if len(bounds) > 0 {
			search.bound = sign * bounds[0].low // all that's known without a solver
		}
		return .Unknown, nil, nil
	}

	snap := snapshot_make(m)
	defer snapshot_destroy(&snap)
	formula := &m.formula
	reduced: Formula
	defer formula_destroy(&reduced)
	if search.presolve {
		deadline :=
			time.tick_add(start, search.time_limit) if search.time_limit > 0 else time.Tick{}
		reduced, search.presolve_report = formula_presolve(
			formula,
			deadline = deadline,
			stop = search.stop,
			work_budget = search.max_deterministic_time,
		)
		formula = &reduced
	}
	s := solver_make(formula)
	defer solver_destroy(&s)
	initial_lp := len(goals) > 0 && initial_search(&s, m, goals[0], search.initial_search)
	hints_apply(m, &s)
	lp_configure_bounds(&s, search, bounds)
	// On mixed clauses the Boolean propagator sees the full constraint.
	// Keep this local so a reused Search retains its configuration.
	if direct {s.linearization_level = 0}
	s.lp_phase = search.lp_phase || initial_lp
	s.lp_root = search.lp_root
	s.stop = search.stop
	if len(bounds) > 0 {
		s.lp_objective = i32(bounds[0].slack)
	}
	defer {
		search.lp_stats = s.lp_stats
		search.restarts, search.propagated = s.restarts, s.propagated
		search.conflicts = s.conflicts + search.repair_report.conflicts
		search.decisions = s.decisions + search.repair_report.decisions
		search.deterministic_time = search_work_used(&s, search)
		search.lp_time = s.lp_time + search.repair_report.lp_wall
		search.lp_work = f64(s.lp.work) * LP_WORK_SECONDS
		when LOKI_LNS_PROFILE {
			search.lns_reused, search.lns_main_reused =
				s.lns_profile.reused, s.lns_profile.main_reused
		}
	}

	reported := make([]int, len(goals))
	defer delete(reported)
	found :: proc(
		s: ^Solver,
		snap: ^Snapshot,
		goals: []Goal,
		sign: int,
		search: ^Search,
		reported: []int,
		start: time.Tick,
	) {
		search.solutions += 1
		if search.solutions == 1 {
			search.first_incumbent_time = time.tick_since(start)
			search.first_incumbent_work = search_work_used(s, search)
		}
		if search.on_solution != nil {
			for g, k in goals {
				reported[k] = sign * goal_cost(g, snap^)
			}
			search.on_solution(search.data, reported)
		}
	}

	s.initial_trace = search
	result = search_round(&s, search, start, fixed[:], 0, priority_order(m, search))
	s.check_rounding = false
	s.initial_trace = nil
	s.lp_phase = search.lp_phase
	if result != .Sat {
		if result == .Unknown && len(bounds) > 0 {
			search.bound = sign * (bounds[0].low + s.int_lb[bounds[0].slack])
		}
		return
	}
	snapshot_save(&s, &snap)
	found(&s, &snap, goals, sign, search, reported, start)

	// With LNS, the main search runs in pieces, from MAIN_BUDGET and twice as
	// long after each that ends with no answer, and LNS tries of LNS_BUDGET
	// take turns with it, getting LNS_SHARE of the deterministic time.
	lns: Lns
	use_lns := !search.no_lns && len(bounds) > 0
	groups: [][]Var
	if search.lns_only == Neighbourhood.Groups {
		groups = search.lns_groups
		use_lns &&= len(groups) > 0
	}
	if use_lns {
		build := time.tick_now()
		lns = lns_make(
			m,
			bounds,
			len(m.formula.int_linears) - int_cons,
			search.seed,
			formula if search.presolve else nil,
			groups,
		)
		search.lns_build_time = time.tick_since(build)
	}
	defer lns_destroy(&lns)

	saved: Phases
	defer phases_destroy(&saved)
	stopped := false
	repair_attempted := false
	goals_loop: for gb, k in bounds {
		lns.retry = nil // success on one priority says little about the next
		// Entering the final goal means all earlier optima have been
		// proved and pinned. Preserve ordinary sizing and work until then.
		tuning: Lns_Tuning
		if k == len(bounds) - 1 {tuning = search.lns_tuning}
		reset_size :=
			tuning.start_fraction > 0 &&
			tuning.start_fraction <= 1 &&
			(k > 0 || tuning.start_fraction != 0.5)
		feedback := !search.lns_final_only || k == len(bounds) - 1
		keep_size := feedback && search.lns_keep_size
		repeat := feedback && search.lns_repeat && search.lns_only == nil
		s.lp_objective = i32(gb.slack) // the LP bounds the goal being lowered
		s.lp_refresh = search.lp_bounds == .Adaptive && k > 0 && s.lp_extra_rows
		main_time, lns_time: f64
		main_budget := MAIN_BUDGET
		groups_exhausted := false
		last := k > 0 && k == len(bounds) - 1
		ranked_lb := 0
		branch_left := 0.0
		if last && gb.weighted_bool && s.has_lp {branch_left = search.lp_branch_budget}
		try_partition := k == 0 && search.partition_budget > 0
		for {
			cost := goal_cost(goals[k], snap)
			if k == 0 && search.solutions == 1 {
				search.first_objective = sign * cost
			}
			if cost == gb.low {
				break // nothing can be lower.
			}
			if try_partition {
				try_partition = false
				probe := probe_partition(&s, m, goals[k], gb, cost, &fixed, search, start)
				if target, ok := probe.?; ok {
					snapshot_save(&s, &snap)
					s.search_work += len(goals[k].lits)
					ensure(goal_cost(goals[k], snap) == target, "partition bound mismatch")
					found(&s, &snap, goals, sign, search, reported, start)
					break // Every disjoint group attained its maximum.
				}
			}

			n := len(fixed)
			branch := branch_left > 0
			try_lns :=
				!branch &&
				use_lns &&
				!groups_exhausted &&
				lns_time * (1 - LNS_SHARE) < main_time * LNS_SHARE
			round: Lns_Round
			budget := 0.0
			if use_lns && !groups_exhausted {
				budget = main_budget
			}
			if branch {budget = branch_left}
			before := deterministic_time(&s) // an LNS try's setup counts as LNS time
			if try_lns {
				// The try starts from the best solution; the main search keeps
				// its own phases, put back after the try.
				setup_start := time.tick_now()
				if search.on_lns_round != nil {
					round.start_work = search_work_used(&s, search)
					round.start_time = time.tick_diff(start, setup_start)
					round.conflicts, round.decisions, round.propagated =
						s.conflicts, s.decisions, s.propagated
					round.lp_time, round.lp_work = s.lp_time, f64(s.lp.work) * LP_WORK_SECONDS
				}
				phases_save(&s, &saved)
				solver_phases_from(&s, snap)
				// Defer intervention until the first actual draw on this goal.
				if reset_size {
					lns_reset_size(&lns, tuning.start_fraction)
					s.search_work += 2 * len(lns.size)
					reset_size = false
				}
				round.kind = lns_choose(&lns, search.lns_only)
				round.goal, round.fraction = k, lns.size[round.kind]
				if tuning.alternatives {lns_release_alternatives(&lns, &s, snap)}
				if tuning.free_integers {lns_release_integers(&lns, &s)}
				lns_hold(&lns, &s, snap, &fixed)
				round.setup = time.tick_since(setup_start)
				if search.on_lns_round != nil {
					round.pool, round.selected, round.holds =
						len(lns.pool), len(lns.queue), len(lns.held_lits)
					round.setup_work = deterministic_time(&s) - before
					for id in lns.queue {
						if lns_unfixed(&s, &lns, id) {
							round.released += 1
						}
					}
				}
				setup := deterministic_time(&s) - before
				limit := LNS_BUDGET / 5 if tuning.short else LNS_BUDGET
				budget = max(limit - setup, limit / 10)
			}
			if !assume_at_most(&s, gb, cost - 1, &fixed) {
				resize(&fixed, n)
				if try_lns {
					phases_restore(&s, saved)
				}
				break
			}
			if search.repair_budget > 0 &&
			   !repair_attempted &&
			   search.max_conflicts == 0 &&
			   cost - (gb.low + s.int_lb[gb.slack]) == 1 &&
			   (!search.repair_require_tightened_bound || s.int_lb[gb.slack] > 0) &&
			   repair_supported(m, goals) {
				repair_budget := search.repair_budget
				if s.int_lb[gb.slack] == 0 && search.repair_trivial_bound_budget > 0 {
					repair_budget = min(repair_budget, search.repair_trivial_bound_budget)
				}
				if search.max_deterministic_time > 0 {
					repair_budget = min(
						repair_budget,
						search.max_deterministic_time -
						search.presolve_report.work -
						deterministic_time(&s),
					)
				}
				if repair_budget > 0 {
					repair_attempted = true
					repair_start := time.tick_now()
					deadline :=
						time.tick_add(start, search.time_limit) if search.time_limit > 0 else time.Tick{}
					ok, stats := repair_at_bound(
						m,
						goals[0],
						gb,
						cost - 1,
						&snap,
						repair_budget,
						deadline,
						search.stop,
					)
					search.repair_report = stats
					search.repair_report.improved = ok
					search.repair_report.wall = time.tick_since(repair_start)
					if ok {
						ensure(
							goal_cost(goals[0], snap) == cost - 1,
							"repair missed the certified bound",
						)
						found(&s, &snap, goals, sign, search, reported, start)
						resize(&fixed, n)
						if try_lns {
							phases_restore(&s, saved)
						}
						break
					}
				}
			}
			when LOKI_LNS_PROFILE {
				if try_lns &&
				   search.on_lns_round != nil {profile_begin(&s, &lns, &round, snap, goals[k])}
			}
			// The LP was already solving with the active objective. Use its
			// point only as a polarity suggestion during reconstruction.
			guide :=
				try_lns &&
				tuning.relaxation &&
				s.has_lp &&
				!s.lp_phase &&
				s.lp_root != .Full_Guided
			if guide {
				s.lp_phase = true
				s.search_work += 1
			}
			if last && !try_lns {s.ranked_lb = &ranked_lb}
			if branch {s.lp_branch, s.lp_refresh = true, true}
			r := search_round(&s, search, start, fixed[:], budget)
			s.ranked_lb = nil
			if branch {s.lp_branch, s.lp_refresh = false, false}
			if guide {s.lp_phase = false}
			resize(&fixed, n)
			if r == .Sat {
				groups_exhausted = false
				if try_lns {
					search.lns_improvements += 1
					// Charge the extra feedback only once it applies. Charging
					// setup could shift a cutoff before the first improvement.
					if keep_size || repeat {s.search_work += 1}
				}
				// Before the phases go back: that takes the solution off the trail.
				snapshot_save(&s, &snap)
				found(&s, &snap, goals, sign, search, reported, start)
				// The bound allows at most cost - 1, so every Sat round lowers
				// the cost. If it didn't, the loop would never end.
				round.gain = cost - goal_cost(goals[k], snap)
				ensure(
					round.gain > 0,
					"loki: internal error: the cost bound didn't lower the cost",
				)
			}
			if try_lns {
				phases_restore(&s, saved)
			}
			spent := deterministic_time(&s) - before
			if try_lns {
				lns_time += spent
				search.lns_deterministic_time += spent
				search.lns_tries += 1
				lns_feedback(&lns, round.kind, r, keep_size, repeat, tuning.halve)
				round.result, round.work = r, spent
				round.local = r == .Unsat && lns_blamed(&lns, &s)
				if search.on_lns_round != nil {
					round.end_time = time.tick_since(start)
					round.next_fraction = lns.size[round.kind]
					round.conflicts = s.conflicts - round.conflicts
					round.decisions = s.decisions - round.decisions
					round.propagated = s.propagated - round.propagated
					round.lp_time = s.lp_time - round.lp_time
					round.lp_work = f64(s.lp.work) * LP_WORK_SECONDS - round.lp_work
					when LOKI_LNS_PROFILE {
						p := &s.lns_profile
						round.propagation = p.propagation - round.propagation
						round.reused = p.reused
						append(&p.interrupted, r == .Unknown)
						p.current = nil
					}
					search.on_lns_round(search.data, round)
				}
			} else {
				if branch {
					branch_left -= spent
					if r == .Unknown {branch_left = 0}
				} else {
					main_time += spent
				}
				if !branch && r == .Unknown {
					// Out of budget with no answer: a proof may need a long
					// run, so give the main search twice as long next time.
					main_budget *= 2
				}
			}

			if r == .Unknown {
				if budget > 0 && !search_used_up(&s, search, start) {
					continue // only this round's budget ran out
				}
				stopped = true
				if last {
					lower := gb.low + max(ranked_lb, s.int_lb[gb.slack])
					search.final_bound = sign * min(cost, lower)
				}
				// Back at level 0: the integer bounds there hold in every solution.
				if k == 0 {
					search.bound = sign * (gb.low + s.int_lb[gb.slack])
				}
				break goals_loop
			}
			if r != .Sat {
				if round.local {
					// Every smaller union would add holds to this refuted
					// neighborhood. Resume unrestricted search until a new
					// incumbent changes those holds or the next goal starts.
					groups_exhausted = lns.all_groups
					continue // this neighbourhood has nothing cheaper
				}
				break // nothing anywhere is cheaper
			}
		}

		if k == 0 {
			search.bound = sign * goal_cost(goals[0], snap)
		}
		if last {search.final_bound = sign * goal_cost(goals[k], snap)}
		search.proven_goals = k + 1
		assume_at_most(&s, gb, goal_cost(goals[k], snap), &fixed)
	}
	search.optimal = !stopped

	costs = make([]int, len(bounds), allocator)
	for g, k in goals {
		costs[k] = goal_cost(g, snap)
	}
	solution = model_solution(m, snap, allocator)
	return result, costs, solution
}

// search_round solves s with the assumptions, within what is left of the
// search's limits, which count from start (the clock) and from s being made
// (conflicts and deterministic time), and within budget (deterministic time
// for this round alone; 0 for none). It returns .Unknown without solving once
// the search's limits are used up.
@(private)
search_round :: proc(
	s: ^Solver,
	search: ^Search,
	start: time.Tick,
	assumptions: []Literal,
	budget: f64,
	order: []Literal = nil,
) -> Result {
	if search.time_limit > 0 {
		left := search.time_limit - time.tick_since(start)
		if left <= 0 {
			return .Unknown
		}
		s.time_limit = left
	}
	if search.max_conflicts > 0 {
		left := search.max_conflicts - s.conflicts
		if left <= 0 {
			return .Unknown
		}
		s.max_conflicts = left
	}
	work := budget
	if search.max_deterministic_time > 0 {
		left :=
			search.max_deterministic_time -
			search.presolve_report.work -
			deterministic_time(s) -
			search.repair_report.work
		if left <= 0 {
			return .Unknown
		}
		work = min(left, budget) if budget > 0 else left
	}
	s.max_deterministic_time = work
	return solve_ordered(s, assumptions, order)
}

@(private)
search_work_used :: proc(s: ^Solver, search: ^Search) -> f64 {
	return search.presolve_report.work + deterministic_time(s) + search.repair_report.work
}

// search_used_up reports whether one of the search's own limits (not a
// round's budget) has run out, or the stop flag is set.
@(private)
search_used_up :: proc(s: ^Solver, search: ^Search, start: time.Tick) -> bool {
	stopped := search.stop != nil && intrinsics.atomic_load(search.stop)
	timed_out := search.time_limit > 0 && time.tick_since(start) >= search.time_limit
	out_of_conflicts := search.max_conflicts > 0 && s.conflicts >= search.max_conflicts
	out_of_work :=
		search.max_deterministic_time > 0 &&
		search_work_used(s, search) >= search.max_deterministic_time
	return stopped || timed_out || out_of_conflicts || out_of_work
}

// model_minimize finds a solution of m with the smallest cost of goal, and
// proves that none is smaller. It is model_minimize_lex with one goal, and
// panics the same way. On .Sat, cost is the best cost found (the optimum,
// unless a limit in search stopped it first) and solution[v] the value of
// variable v; the caller owns solution and frees it with delete. On .Unsat, m
// has no solution at all.
model_minimize :: proc(
	m: ^Model,
	goal: Goal,
	allocator := context.allocator,
	search: ^Search = nil,
) -> (
	result: Result,
	cost: int,
	solution: []bool,
) {
	goals := [1]Goal{goal}
	costs: []int

	result, costs, solution = model_minimize_lex(m, goals[:], allocator, search)
	defer delete(costs, allocator)
	if result == .Sat {
		cost = costs[0]
	}

	return result, cost, solution
}

// model_maximize is model_minimize for the largest value of goal. It
// minimizes the goal with every weight and coef negated, and returns the value
// itself; on_solution and search.bound get values too. It panics if the goal
// doesn't fit, before it allocates anything: a panic skips deferred frees.
model_maximize :: proc(
	m: ^Model,
	goal: Goal,
	allocator := context.allocator,
	search: ^Search = nil,
) -> (
	result: Result,
	value: int,
	solution: []bool,
) {
	start := time.tick_now() // the time limit covers negating the goal too
	if !goal_fits(m, goal) {
		panic("loki: objective weights too large: see SUM_LIMIT")
	}
	neg := Goal {
		lits    = goal.lits,
		weights = make([]int, len(goal.lits)),
		vars    = goal.vars,
		coefs   = make([]int, len(goal.vars)),
	}
	defer delete(neg.weights)
	defer delete(neg.coefs)

	for _, i in goal.lits {
		neg.weights[i] = -(goal.weights[i] if goal.weights != nil else 1)
	}

	for _, i in goal.vars {
		neg.coefs[i] = -(goal.coefs[i] if goal.coefs != nil else 1)
	}

	goals := [1]Goal{neg}
	costs: []int
	result, costs, solution = minimize_lex(m, goals[:], -1, search, allocator, start)
	defer delete(costs, allocator)
	if result == .Sat {
		value = -costs[0]
	}
	return result, value, solution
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
	s := model_solver_make(m)
	defer solver_destroy(&s)
	result, solution = model_solver_solve(m, &s, nil, allocator)
	if result != .Unsat {
		return
	}

	// the failed labels, as rule names
	broken = make([]string, len(s.failed_assumptions), allocator)
	for f, i in s.failed_assumptions {
		broken[i], _ = model_rule_name(m, f)
	}
	return result, solution, broken
}

// model_rule_name returns the name of the rule whose label is l, and false if
// no rule has that label. The name belongs to m.
model_rule_name :: proc(m: ^Model, l: Literal) -> (string, bool) {
	for r in m.rules {
		if r.label == l {
			return r.name, true
		}
	}
	return "", false
}

// model_solver_make returns a solver for m as it is now, with m's hints as
// its first phases. Solve it with model_solver_solve, as many times as you
// like: what it learns in one solve speeds up the next. It only fits m as it
// was when made, so after any change to m (model_solver_solve can make one:
// see there) make a new one. Free it with solver_destroy.
model_solver_make :: proc(m: ^Model, allocator := context.allocator) -> Solver {
	s := solver_make(&m.formula, allocator)
	hints_apply(m, &s)
	return s
}

// model_solver_solve solves s, made by model_solver_make for m, with every
// rule in force and the assumptions (literals held true for this solve only).
// On .Sat, solution[v] gives the value of variable v; the caller frees it with
// delete. Reading an integer's value can add a literal to m, and then s no
// longer fits m. On .Unsat, s.failed_assumptions holds the rule labels and
// assumptions to blame (see model_rule_name); it is empty when m is Unsat
// with none of them. search, if given, sets hint priority and the limits for this solve
// (time_limit, max_conflicts, max_deterministic_time, stop; the optimization
// settings don't apply) and gets its conflicts and deterministic_time. A
// limit ends the call with .Unknown.
model_solver_solve :: proc(
	m: ^Model,
	s: ^Solver,
	assumptions: []Literal,
	allocator := context.allocator,
	search: ^Search = nil,
) -> (
	result: Result,
	solution: []bool,
) {
	start_conflicts, start_work := s.conflicts, deterministic_time(s)
	if search != nil {
		s.time_limit = search.time_limit
		s.max_conflicts = search.max_conflicts
		s.max_deterministic_time = search.max_deterministic_time
		s.stop = search.stop
	}
	defer if search != nil {
		search.conflicts = s.conflicts - start_conflicts
		search.deterministic_time = deterministic_time(s) - start_work
		// s may outlive search, and its stop flag with it.
		s.time_limit, s.max_conflicts, s.max_deterministic_time, s.stop = 0, 0, 0, nil
	}

	all := make([]Literal, len(m.rules) + len(assumptions))
	defer delete(all)
	for r, i in m.rules {
		all[i] = r.label
	}
	copy(all[len(m.rules):], assumptions)

	result = solve_ordered(s, all, priority_order(m, search))
	if result == .Sat {
		solution = solve_solution(m, s, allocator)
	}
	return result, solution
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
		delete(x.eqs)
	}
	delete(m.ints)
	delete(m.hints)
	delete(m.int_hints)
	formula_destroy(&m.formula)
	for r in m.rules {
		delete(r.name, m.rules.allocator)
	}
	delete(m.rules)
}

// model_solve solves m with every rule in force. The formula is left unchanged.
// On .Sat, solution[v] gives the value of variable v (zero-based).
// The caller owns the solution and frees it with delete. search, if given,
// sets the limits (time_limit, max_conflicts, max_deterministic_time, stop;
// the optimization settings don't apply) and gets conflicts and
// deterministic_time. A limit ends the call with .Unknown.
model_solve :: proc(
	m: ^Model,
	allocator := context.allocator,
	search: ^Search = nil,
) -> (
	result: Result,
	solution: []bool,
) {
	s := model_solver_make(m)
	defer solver_destroy(&s)
	return model_solver_solve(m, &s, nil, allocator, search)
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
