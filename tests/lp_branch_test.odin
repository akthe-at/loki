package tests

import loki ".."
import "core:math/rand"
import "core:testing"

// Enumerate before the optimizer adds its cost variables. Include objectives
// in which the unconstrained secondary optimum sacrifices the first goal.
@(test)
branch_enumerated :: proc(t: ^testing.T) {
	rand.reset(29391)
	for trial in 0 ..< 192 {
		m: loki.Model
		defer loki.model_destroy(&m)
		x, terms: [7]loki.Literal
		w: [7]int
		for &l, i in x {
			l = loki.new_bool_var(&m)
			terms[i] = loki.lit_not(l) if rand.int_max(2) == 0 else l
			w[i] = rand.int_max(15) - 7
			if trial % 2 == 0 {loki.add_hint(&m, l, false)}
		}
		w[0], w[1] = -5, 3
		loki.add_linear(&m, x[:], {1, 2, 1, 2, 1, 2, 1}, .Le, 3 + rand.int_max(5))
		for _ in 0 ..< 6 {
			a, b := x[rand.int_max(7)], x[rand.int_max(7)]
			if rand.int_max(2) == 0 {a = loki.lit_not(a)}
			if rand.int_max(2) == 0 {b = loki.lit_not(b)}
			loki.add_clause(&m, a, b)
		}
		best, second := max(int), max(int)
		for mask in 0 ..< 128 {
			bits: [7]bool
			for &v, i in bits {v = mask & (1 << uint(i)) != 0}
			if !loki.formula_satisfied(m.formula, bits[:]) {continue}
			p, q := 0, 0
			for l, i in terms {
				if i < 3 && bits[i] {p -= 1}
				if loki.lit_is_true(l, bits[:]) {q += w[i]}
			}
			if p < best || p == best && q < second {best, second = p, q}
		}
		goals := []loki.Goal {
			{lits = x[:3], weights = {-1, -1, -1}},
			{},
			{lits = terms[:], weights = w[:]},
		}
		s: loki.Search
		loki.search_branch_profile(&s, 3)
		s.presolve = trial % 3 == 0
		s.no_lns = trial % 5 == 0
		if trial % 7 == 0 {s.lp_branch_budget = 1e-12}
		if trial % 11 == 0 {s.linearization_level = 0}
		r, cost, bits := loki.model_minimize_lex(&m, goals, search = &s)
		defer delete(cost)
		defer delete(bits)
		if best == max(int) {testing.expect(t, r == .Unsat && s.final_bound == nil); continue}
		if !testing.expect_value(t, r, loki.Result.Sat) {return}
		bound, ok := s.final_bound.?
		testing.expect(t, ok && bound == second && s.optimal && s.proven_goals == 3)
		testing.expect(t, cost[0] == best && cost[1] == 0 && cost[2] == second && s.bound == best)
		testing.expect(t, loki.formula_satisfied(m.formula, bits))
	}
}

@(test)
branch_limits :: proc(t: ^testing.T) {
	for budget in ([]f64{0.000000001, 0.0001, 0.001, 0.005, 0}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		x: [60]loki.Literal
		w: [60]int
		for &l, i in x {
			l = loki.new_bool_var(&m)
			w[i] = -1 - i % 3
			loki.add_hint(&m, l, false)
		}
		loki.begin_rule(&m, "pairs")
		for i in 0 ..< 30 {loki.add_linear(&m, x[2 * i:2 * i + 2], nil, .Le, 1)}
		loki.end_rule(&m)
		s := loki.Search {
			max_deterministic_time = budget,
			lp_branch_budget       = 0.05,
			final_bound            = 17,
		}
		goals := []loki.Goal{{}, {lits = x[:], weights = w[:]}}
		r, v, bits := loki.model_minimize_lex(&m, goals, search = &s)
		defer delete(v)
		defer delete(bits)
		if r == .Unknown {
			testing.expect(t, budget > 0 && !s.optimal && s.final_bound == nil)
			continue
		}
		bound, ok := s.final_bound.?
		testing.expect(t, r == .Sat && s.proven_goals >= 1 && ok && s.bound == 0)
		testing.expect(t, bound <= -80 && v[1] >= -80 && loki.formula_satisfied(m.formula, bits))
		if budget == 0 {testing.expect(t, s.optimal && v[1] == -80 && bound == -80)}
	}
}

// Cancel immediately after a better solution. The upper cutoff for a
// subsequent improvement must never be reported as a lower bound.
@(test)
branch_cancel :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a, b := loki.new_bool_var(&m), loki.new_bool_var(&m)
	loki.add_linear(&m, {a, b}, nil, .Le, 1)
	loki.add_hint(&m, a, false)
	loki.add_hint(&m, b, false)
	stop := false
	s := loki.Search {
		stop = &stop,
		data = &stop,
		lp_branch_budget = 0.1,
		on_solution = proc(data: rawptr, costs: []int) {
			if costs[1] < 0 {(^bool)(data)^ = true}
		},
	}
	goals := []loki.Goal{{}, {lits = {a, b}, weights = {-3, -4}}}
	r, cost, bits := loki.model_minimize_lex(&m, goals, search = &s)
	defer delete(cost)
	defer delete(bits)
	if !testing.expect(t, r == .Sat && stop && s.solutions == 2) {return}
	lower, ok := s.final_bound.?
	testing.expect(t, ok && lower <= -4 && cost[1] >= -4 && cost[1] < 0)
	testing.expect(t, s.proven_goals >= 1 && loki.formula_satisfied(m.formula, bits))
	s.stop, s.on_solution = nil, nil
	r2, _, sol := loki.model_minimize(&m, goals[1], search = &s)
	defer delete(sol)
	testing.expect(t, r2 == .Sat && s.optimal && s.final_bound == nil)
}
