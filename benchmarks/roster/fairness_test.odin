package main

import loki "../.."
import "core:testing"
import "core:time"

// Exercise the same objective builder as the adapter with a fresh model
// per call. Two workers fit day zero individually, never simultaneously.
@(test)
coverage_priority :: proc(t: ^testing.T) {
	for targets in ([2]bool{false, true}) {
		for first in ([2]bool{false, true}) {
			m: loki.Model
			defer loki.model_destroy(&m)
			work: [9]loki.Literal
			for &x in work {x = loki.new_bool_var(&m)}
			for i in 0 ..< 3 {
				loki.add_linear(&m, work[3 * i:3 * i + 3], nil, .Le, 1)
				loki.add_clause(&m, loki.lit_not(work[3 * i + 2]))
				if i > 0 {loki.add_clause(&m, loki.lit_not(work[3 * i + 1]))}
			}
			loki.add_linear(&m, {work[0], work[3], work[6]}, nil, .Le, 2)
			{
				solver := loki.model_solver_make(&m)
				defer loki.solver_destroy(&solver)
				result, bits := loki.model_solver_solve(&m, &solver, work[:2])
				defer delete(bits)
				testing.expect_value(t, result, loki.Result.Unsat)
			}
			high, low := fairness_range(&m, targets)
			goals := []loki.Goal {
				{lits = work[:], weights = {-1, -1, -1, -1, -1, -1, -1, -1, -1}},
				{vars = {high, low}, coefs = {1, -1}},
				{lits = {work[6]}},
			}
			r := Recorder {
				first = first,
			}
			defer delete(r.events)
			search := loki.Search {
				on_solution  = record,
				data         = &r,
				stop         = &r.stopped,
				proven_goals = 99,
			}
			r.search = &search
			r.start = time.tick_now()
			result, costs, bits := loki.model_minimize_lex(&m, goals, search = &search)
			defer delete(costs)
			defer delete(bits)
			testing.expect_value(t, result, loki.Result.Sat)
			a, b := 0, 0
			for i in 0 ..< 3 {
				testing.expect(t, !bits[3 * i + 2] && !(bits[3 * i] && bits[3 * i + 1]))
				a += int(bits[3 * i])
				b += int(bits[3 * i + 1])
			}
			testing.expect_value(t, costs[0], -a - b)
			testing.expect_value(
				t,
				costs[1],
				max(abs(a - 1), abs(b - 2)) if targets else max(a, b),
			)
			testing.expect_value(t, costs[2], int(bits[6]))
			if first {
				testing.expect_value(t, len(r.events), 1)
				testing.expect(t, !search.optimal && search.proven_goals < 3)
			} else {
				testing.expect(t, search.optimal && search.proven_goals == 3)
				testing.expect(t, a == 2 && b == 1 && bits[1] && bits[6])
			}
		}
	}
}
