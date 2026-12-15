package tests

import loki ".."
import "core:math/rand"
import "core:testing"

// A full cover can be impossible even when every group has candidates.
// The first goal still needs unrestricted search after the probe.
@(test)
partition_unreachable :: proc(t: ^testing.T) {
	for presolve in ([2]bool{false, true}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		x: [9]loki.Literal
		for &l in x {l = loki.new_bool_var(&m); loki.add_hint(&m, l, false)}
		for i in 0 ..< 3 {loki.add_linear(&m, x[3 * i:3 * i + 3], nil, .Le, 1)}
		loki.begin_rule(&m, "no simultaneous choices")
		for a in x[:3] {
			for b in x[3:6] {loki.add_clause(&m, loki.lit_not(a), loki.lit_not(b))}
		}
		loki.end_rule(&m)
		g := []loki.Goal {
			{lits = x[:], weights = {-1, -1, -1, -1, -1, -1, -1, -1, -1}},
			{lits = {x[3], x[8]}, weights = {-3, -5}},
		}
		s := loki.Search {
			partition_budget    = 0.025,
			linearization_level = 0,
			presolve            = presolve,
		}
		result, cost, bits := loki.model_minimize_lex(&m, g, search = &s)
		defer delete(cost)
		defer delete(bits)
		if !testing.expect_value(t, result, loki.Result.Sat) {return}
		testing.expect(t, s.optimal && s.proven_goals == 2 && cost[0] == -2 && cost[1] == -8)
		testing.expect(t, loki.lit_is_true(x[3], bits) && loki.lit_is_true(x[8], bits))
	}
}

@(test)
partition_bound_and_limits :: proc(t: ^testing.T) {
	for budget in ([]f64{0.025, 1e-12}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		x: [9]loki.Literal
		for &l in x {
			l = loki.new_bool_var(&m)
			loki.add_hint(&m, l, false)
		}
		for i in 0 ..< 3 {loki.add_linear(&m, x[3 * i:3 * i + 3], nil, .Le, 1)}
		log: Seen
		defer delete(log.costs)
		s := loki.Search {
			linearization_level = 0,
			partition_budget    = budget,
			no_lns              = true,
			on_solution         = record,
			data                = &log,
		}
		r, v, bits := loki.model_maximize(&m, {lits = x[:]}, search = &s)
		defer delete(bits)
		testing.expect(t, r == .Sat && v == 3 && s.optimal && s.bound == 3)
		testing.expect_value(t, s.first_objective, 0)
		if budget > 0.01 {testing.expect_value(t, len(log.costs), 2)}
		testing.expect(t, log.costs[0] == 0 && log.costs[len(log.costs) - 1] == 3)
	}
}

// Enumerate the original assignments before adding the optimizer's slack.
@(test)
partition_enumerated :: proc(t: ^testing.T) {
	rand.reset(1241)
	for trial in 0 ..< 192 {
		m: loki.Model
		defer loki.model_destroy(&m)
		x, goal: [6]loki.Literal
		w: [6]int
		maximize := trial % 2 == 0
		for &l, i in x {
			l = loki.new_bool_var(&m)
			if rand.int_max(2) == 0 {l = loki.lit_not(l)}
			loki.add_hint(&m, l, false)
			goal[i] = l
			w[i] = 3 if maximize else -3
			if rand.int_max(2) == 0 {goal[i] = loki.lit_not(l); w[i] = -w[i]}
		}
		loki.add_linear(&m, x[:3], nil, .Le, 1)
		switch trial % 8 {
		case 0, 1:
			loki.add_linear(&m, x[3:], nil, .Le, 1, {x[0]})
		case 2:
			loki.add_linear(&m, x[2:5], nil, .Le, 1)
		case 3:
			goal[5] = goal[4]
		case 4:
			w[0] = 0
		case:
		}
		if trial % 8 >= 3 {loki.add_linear(&m, x[3:], nil, .Le, 1)}
		for _ in 0 ..< rand.int_max(8) {
			a, b := x[rand.int_max(6)], x[rand.int_max(6)]
			if rand.int_max(2) == 0 {a = loki.lit_not(a)}
			if rand.int_max(2) == 0 {b = loki.lit_not(b)}
			loki.add_clause(&m, a, b)
		}
		best := min(int) if maximize else max(int)
		feasible := false
		for mask in 0 ..< 64 {
			values: [6]bool
			for &v, i in values {v = mask & (1 << uint(i)) != 0}
			if !loki.formula_satisfied(m.formula, values[:]) {continue}
			feasible = true
			cost := 0
			for l, i in goal {if loki.lit_is_true(l, values[:]) {cost += w[i]}}
			best = max(best, cost) if maximize else min(best, cost)
		}
		s := loki.Search {
			partition_budget = 0.025,
			presolve         = trial % 3 == 0,
		}
		if trial % 5 != 0 {s.linearization_level = 0}
		g := loki.Goal {
			lits    = goal[:],
			weights = w[:],
		}
		r: loki.Result
		value: int
		bits: []bool
		if maximize {r, value, bits = loki.model_maximize(&m, g, search = &s)} else {r, value, bits = loki.model_minimize(&m, g, search = &s)}
		defer delete(bits)
		if !feasible {testing.expect_value(t, r, loki.Result.Unsat); continue}
		if !testing.expect_value(t, r, loki.Result.Sat) {return}
		testing.expect(t, s.optimal && s.bound == best && value == best)
		testing.expect(t, loki.formula_satisfied(m.formula, bits))
	}
}

// Stop at the first incumbent or just after the probe's setup. A cutoff
// cannot certify the untouched incumbent against the partition bound.
@(test)
partition_preserves_incumbent :: proc(t: ^testing.T) {
	for cancel in ([2]bool{false, true}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		x: [60]loki.Literal
		for &l in x {l = loki.new_bool_var(&m); loki.add_hint(&m, l, false)}
		for i in 0 ..< 20 {loki.add_linear(&m, x[3 * i:3 * i + 3], nil, .Le, 1)}
		State :: struct {
			s:            ^loki.Search,
			cancel, stop: bool,
		}
		state := State {
			cancel = cancel,
		}
		s := loki.Search {
			linearization_level = 0,
			partition_budget = 0.025,
			stop = &state.stop,
			data = &state,
			on_solution = proc(data: rawptr, costs: []int) {
				a := (^State)(data)
				if a.cancel {a.stop = true} else {a.s.max_deterministic_time = a.s.first_incumbent_work + 0.0000033}
			},
		}
		state.s = &s
		r, v, bits := loki.model_maximize(&m, {lits = x[:]}, search = &s)
		defer delete(bits)
		testing.expect(
			t,
			r == .Sat && v == 0 && s.solutions == 1 && !s.optimal && s.proven_goals == 0,
		)
		testing.expect(t, loki.formula_satisfied(m.formula, bits))
		if !cancel {testing.expect(t, s.deterministic_time >= s.max_deterministic_time)}
	}
}
