package tests

import loki ".."
import "core:testing"

@(test)
binary_model_search :: proc(t: ^testing.T) {
	record :: proc(data: rawptr, values: []int) {
		append((^[dynamic]int)(data), values[0])
	}
	for profile in ([]loki.Binary_Search{.Tree, .Auto}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		x, y := loki.new_bool_var(&m), loki.new_bool_var(&m)
		loki.add_clause(&m, x, y)
		loki.add_hint(&m, x, true)
		g := loki.Goal {
			lits    = {x, loki.lit_not(y), x},
			weights = {-5, -3, 1},
		}
		trace: [dynamic]int
		defer delete(trace)
		s := loki.Search {
			binary_search = profile,
			data          = &trace,
			on_solution   = record,
		}
		status, value, bits := loki.model_maximize(&m, g, search = &s)
		defer delete(bits)
		testing.expect_value(t, status, loki.Result.Sat)
		testing.expect_value(t, value, 0)
		testing.expect_value(t, s.bound, 0)
		testing.expect_value(t, s.first_objective, -7)
		testing.expect_value(t, s.proven_goals, 1)
		testing.expect_value(t, s.lp_stats.root_calls, 1)
		testing.expect_value(t, len(trace), s.solutions)
		testing.expect_value(t, trace[0], -7)
		testing.expect_value(t, trace[len(trace) - 1], 0)
		testing.expect(t, loki.formula_satisfied(m.formula, bits))
		clear(&trace)
		// Reuse must clear reports and retain the selected profile.
		s.time_limit = 1
		stopped, _, none := loki.model_minimize(&m, g, search = &s)
		defer delete(none)
		testing.expect_value(t, stopped, loki.Result.Unknown)
		testing.expect_value(t, s.solutions, 0)
		testing.expect(t, !s.optimal && s.final_bound == nil)
		s.time_limit = 0
		result, costs, second := loki.model_minimize_lex(&m, []loki.Goal{g}, search = &s)
		defer delete(second)
		defer delete(costs)
		testing.expect_value(t, result, loki.Result.Sat)
		testing.expect_value(t, costs[0], -7)
		testing.expect_value(t, s.bound, -7)
		testing.expect_value(t, s.binary_search, profile)
		testing.expect_value(t, len(m.ints), 0)
	}
}

@(test)
binary_model_fallback :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a, b, c := loki.new_bool_var(&m), loki.new_bool_var(&m), loki.new_bool_var(&m)
	loki.add_clause(&m, a, b, c)
	loki.add_clause(&m, loki.lit_not(a), b, c)
	s := loki.Search {
		binary_search = .Auto,
	}
	g := loki.Goal {
		lits    = {a, b, c},
		weights = {1, 2, 3},
	}
	status, cost, bits := loki.model_minimize(&m, g, search = &s)
	defer delete(bits)
	testing.expect_value(t, status, loki.Result.Sat)
	testing.expect_value(t, cost, 2)
	testing.expect(t, s.optimal && s.lp_work == 0 && s.linearization_level == nil)
	// A second ranked goal must still be considered.
	result, costs, solution := loki.model_minimize_lex(
		&m,
		[]loki.Goal{{lits = {c}}, g},
		search = &s,
	)
	defer delete(costs)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, s.proven_goals, 2)
	testing.expect_value(t, costs[1], 2)
}
