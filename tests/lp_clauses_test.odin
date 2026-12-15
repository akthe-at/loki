package tests

import loki ".."
import "core:math/rand"
import "core:testing"

@(test)
lp_clauses_enumerated :: proc(t: ^testing.T) {
	rand.reset(923)
	for i in 0 ..< 128 {
		m: loki.Model
		defer loki.model_destroy(&m)
		x: [6]loki.Literal
		w: [6]int
		for &l, j in x {
			l = loki.new_bool_var(&m)
			if rand.int_max(2) == 0 {l = loki.lit_not(l)}
			w[j] = rand.int_max(15) - 7
		}
		rows: [16][4]loki.Literal
		for &row in rows {
			for &l in row {
				l = x[rand.int_max(len(x))]
				if rand.int_max(2) == 0 {l = loki.lit_not(l)}
			}
			loki.add_clause(&m, ..row[:])
		}
		if i % 9 == 0 {
			loki.add_clause(&m, x[0])
			loki.add_clause(&m, loki.lit_not(x[0]))
		}
		best_min, best_max := max(int), min(int)
		for mask in 0 ..< 1 << len(x) {
			values: [6]bool
			for &b, j in values {b = mask & (1 << uint(j)) != 0}
			valid := i % 9 != 0
			for row in rows {
				ok := false
				for l in row {ok ||= loki.lit_is_true(l, values[:])}
				valid &&= ok
			}
			if !valid {continue}
			cost := 0
			for l, j in x {if loki.lit_is_true(l, values[:]) {cost += w[j]}}
			best_min, best_max = min(best_min, cost), max(best_max, cost)
		}
		g := loki.Goal {
			lits    = x[:],
			weights = w[:],
		}
		for maximize in ([2]bool{false, true}) {
			s := loki.Search {
				lp_bounds      = .Clauses if i % 8 < 4 else .Adaptive,
				presolve       = i % 2 == 0,
				initial_search = .Selective,
			}
			if i % 4 >= 2 {s.lp_root = .Full}
			status: loki.Result
			value: int
			bits: []bool
			if maximize {
				status, value, bits = loki.model_maximize(&m, g, search = &s)
			} else {
				status, value, bits = loki.model_minimize(&m, g, search = &s)
			}
			defer delete(bits)
			if best_min == max(int) {
				testing.expect_value(t, status, loki.Result.Unsat)
				continue
			}
			if !testing.expect_value(t, status, loki.Result.Sat) {return}
			testing.expect_value(t, value, best_max if maximize else best_min)
			testing.expect(t, s.optimal && s.bound == value)
			testing.expect(t, loki.formula_satisfied(m.formula, bits))
		}
	}
}

@(test)
lp_bounds_ranked :: proc(t: ^testing.T) {
	for presolve in ([2]bool{false, true}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		a, b, c := loki.new_bool_var(&m), loki.new_bool_var(&m), loki.new_bool_var(&m)
		x := loki.new_int_var_from_values(&m, {-2, 0, 3})
		loki.begin_rule(&m, "choose")
		loki.add_clause(&m, a, b, c)
		loki.end_rule(&m)
		loki.add_hint(&m, a, true)
		loki.add_hint(&m, x, 3)
		goals := []loki.Goal {
			{},
			{lits = {a, b, c}},
			{lits = {a, b, c}, weights = {5, -3, 1}, vars = {x}},
		}
		s := loki.Search {
			lp_bounds = .Adaptive,
			no_lns    = true,
		}
		loki.search_adaptive_profile(&s, len(goals))
		s.presolve = presolve
		stop := true
		s.stop = &stop
		for i in 0 ..< 3 {
			stop = i == 0
			s.max_deterministic_time = 1e-12 if i == 1 else 0
			result, costs, bits := loki.model_minimize_lex(&m, goals, search = &s)
			defer delete(costs)
			defer delete(bits)
			if i < 2 {
				testing.expect_value(t, result, loki.Result.Unknown)
				testing.expect(t, !s.optimal && s.solutions == 0)
				continue
			}
			if !testing.expect_value(t, result, loki.Result.Sat) {return}
			testing.expect(t, s.optimal && s.proven_goals == len(goals))
			testing.expect(t, costs[0] == 0 && costs[1] == 1 && costs[2] == -5)
			testing.expect(t, loki.lit_is_true(b, bits))
		}
	}
}
