package tests

import loki ".."
import "core:testing"

@(test)
all_different_checks_every_assignment :: proc(t: ^testing.T) {
	for a in -1 ..= 1 {
		for b in -1 ..= 1 {
			for c in -1 ..= 2 {
				m: loki.Model
				defer loki.model_destroy(&m)
				x := loki.new_int_var_from_values(&m, {-1, 1})
				y := loki.new_int_var(&m, -1, 1)
				z := loki.new_int_var(&m, -1, 2)
				loki.add_all_different(&m, {x, y, z})
				loki.add_clause(&m, loki.int_eq(&m, x, a))
				loki.add_clause(&m, loki.int_eq(&m, y, b))
				loki.add_clause(&m, loki.int_eq(&m, z, c))
				result, solution := loki.model_solve(&m)
				defer delete(solution)
				want :=
					loki.Result.Sat if a != 0 && a != b && a != c && b != c else loki.Result.Unsat
				testing.expectf(
					t,
					result == want,
					"(%d, %d, %d): got %v, want %v",
					a,
					b,
					c,
					result,
					want,
				)
			}
		}
	}
}

@(test)
all_different_handles_empty_singleton_and_repeated_input :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 2, 2)
	loki.add_all_different(&m, {})
	loki.add_all_different(&m, {x})
	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	loki.add_all_different(&m, {x, x})
	after, final_solution := loki.model_solve(&m)
	defer delete(final_solution)
	testing.expect_value(t, after, loki.Result.Unsat)
}

@(test)
all_different_reports_its_rule :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)

	x := loki.new_int_var(&m, 2, 2)
	y := loki.new_int_var(&m, 2, 2)
	loki.begin_rule(&m, "different_workers")
	loki.add_all_different(&m, {x, y})
	loki.end_rule(&m)
	result, solution, broken := loki.model_explain(&m)
	defer delete(solution)
	defer delete(broken)
	testing.expect_value(t, result, loki.Result.Unsat)
	testing.expect_value(t, len(broken), 1)
	if len(broken) == 1 {
		testing.expect_value(t, broken[0], "different_workers")
	}

}
