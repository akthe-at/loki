package loki

import "core:time"

// The partition profile adds a single bounded probe to ranked optimization.
search_partition_profile :: proc(search: ^Search, goal_count: int) {
	search_adaptive_profile(search, goal_count)
	if goal_count > 0 {search.lp_bounds = .Adaptive}
	if goal_count > 1 {search.partition_budget = 0.025}
}

// Given n equal rewards partitioned into k at-most-one rows, at least
// n-k rewards must be lost. At equality every row needs one true term.
// Keep the cutoff literal on each clause so learned reasons remain valid
// after the probe, including when the target proves unreachable.
@(private)
probe_partition :: proc(
	s: ^Solver,
	m: ^Model,
	g: Goal,
	gb: Goal_Bound,
	cost: int,
	fixed: ^[dynamic]Literal,
	search: ^Search,
	start: time.Tick,
) -> Maybe(int) {
	if len(g.vars) != 0 ||
	   len(g.lits) < 2 ||
	   gb.weighted_bool ||
	   search_used_up(s, search, start) {return nil}
	backtrack(s, 0)
	if cost <= gb.low + s.int_lb[gb.slack] {return nil}
	end := deterministic_time(s) + search.partition_budget
	rows: [dynamic]int
	defer delete(rows)
	unit := abs(g.weights[0]) if g.weights != nil else 1
	if unit == 0 || !find_partition(s, m, g, &rows, search, start, end) {return nil}
	target := gb.low + (len(g.lits) - len(rows)) * unit
	if target < gb.low + s.int_lb[gb.slack] || cost <= target {return nil}
	n := len(fixed)
	defer resize(fixed, n)
	s.search_work += 1
	if !assume_at_most(s, gb, target, fixed) || len(fixed) != n + 1 {return nil}
	guard := lit_not(fixed[n])
	if lit_value(s, guard) != .Undef {return nil}
	clause: [dynamic]Literal
	defer delete(clause)
	add: for i in rows {
		if deterministic_time(s) >= end || search_used_up(s, search, start) {return nil}
		clear(&clause)
		append(&clause, guard)
		for l, j in m.formula.linears[i].lits {
			if j > 0 &&
			   j % PROPAGATE_CHECK == 0 &&
			   (deterministic_time(s) >= end || search_used_up(s, search, start)) {return nil}
			s.search_work += 1
			switch lit_value(s, l) {
			case .True:
				continue add
			case .False:
			case .Undef:
				append(&clause, l)
			}
		}
		// The guard and at least one alternative must both be unassigned
		// when attaching watches to a solver that has already propagated.
		if len(clause) < 2 {return nil}
		s.search_work += len(clause) + 2
		attach(s, clause_alloc(s, clause[:], learned = false, lbd = 0))
	}
	budget := end - deterministic_time(s)
	if budget <= 0 {return nil}
	if search_round(s, search, start, fixed[:], budget) != .Sat {return nil}
	return target
}

// Match the original objective literals before presolve removes fixed
// choices. Prefer longer rows to pair conflicts. An incomplete greedy
// cover gives no certificate.
@(private)
find_partition :: proc(
	s: ^Solver,
	m: ^Model,
	g: Goal,
	rows: ^[dynamic]int,
	search: ^Search,
	start: time.Tick,
	end: f64,
) -> bool {
	want := make([]i8, m.formula.num_vars)
	defer delete(want)
	s.search_work += len(want)
	for l, i in g.lits {
		if i % PROPAGATE_CHECK == 0 &&
		   (deterministic_time(s) >= end || search_used_up(s, search, start)) {return false}
		s.search_work += 1
		w := g.weights[i] if g.weights != nil else 1
		if w == 0 || want[lit_var(l)] != 0 {return false}
		want[lit_var(l)] = 1 if lit_is_neg(l) == (w > 0) else -1
	}
	count := 0
	for pairs in ([2]bool{false, true}) {
		row: for c, i in m.formula.linears {
			s.search_work += 1
			if i % PROPAGATE_CHECK == 0 &&
			   (deterministic_time(s) >= end || search_used_up(s, search, start)) {return false}
			if c.k != 1 ||
			   len(c.enforcement) != 0 ||
			   len(c.lits) < 2 ||
			   (len(c.lits) == 2) != pairs {continue}
			for l, j in c.lits {
				if j > 0 &&
				   j % PROPAGATE_CHECK == 0 &&
				   (deterministic_time(s) >= end ||
						   search_used_up(s, search, start)) {return false}
				s.search_work += 1
				if c.weights[j] != 1 ||
				   want[lit_var(l)] != (-1 if lit_is_neg(l) else 1) {continue row}
			}
			for l in c.lits {
				// A repeated variable cannot count toward the cover twice.
				if want[lit_var(l)] == 0 {return false}
				want[lit_var(l)] = 0
			}
			s.search_work += len(c.lits)
			count += len(c.lits)
			append(rows, i)
			if count == len(g.lits) {return true}
		}
	}
	return false
}
