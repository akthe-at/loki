package loki

import "core:testing"

@(test)
max_caps_target_before_search :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)

	x := new_int_var(&m, 0, 3)
	y := new_int_var(&m, 0, 5)

	target := new_int_var(&m, 0, 10)
	add_max_equality(&m, target, {x, y})

	s := solver_make(&m.formula)
	defer solver_destroy(&s)

	testing.expect(t, !s.proven_unsat)
	testing.expect(t, propagate(&s) == NO_REASON)
	testing.expect_value(t, s.decisions, 0)
	testing.expect_value(t, s.int_ub[target], 5)
}
