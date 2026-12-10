package loki

import "core:testing"

// The size check looks at every variable, not only the first.
@(test)
differences_fit_checks_every_variable :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	target := new_int_var(&m, 0, 10)
	small := new_int_var(&m, -10, 10)
	huge := new_int_var(&m, -SUM_LIMIT, SUM_LIMIT) // spans 2 * SUM_LIMIT on its own

	testing.expect(t, differences_fit(&m, target, {small, small, small}))
	testing.expect(t, !differences_fit(&m, target, {small, huge}))
	testing.expect(t, !differences_fit(&m, target, {huge, small}))
}

// The pairs are target and one variable, not the variables with each other:
// a huge target doesn't fit beside any variable.
@(test)
differences_fit_pairs_each_variable_with_the_target :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	huge := new_int_var(&m, -SUM_LIMIT, SUM_LIMIT)
	small := new_int_var(&m, -10, 10)

	testing.expect(t, !differences_fit(&m, huge, {small}))
	testing.expect(t, !differences_fit(&m, huge, {small, small}))
}
