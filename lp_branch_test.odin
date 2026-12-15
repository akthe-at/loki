#+private
package loki

import "core:testing"

@(test)
branch_order :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a, b, c := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
	x := new_int_var(&m, 0, 3)
	add_mixed_linear(&m, {a, b, c}, nil, {x}, {-1}, .Eq, 0)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	lp_init(&s)
	s.lp_branch_next = -1
	s.lp.x[s.lp_col_of_var[lit_var(a)]] = 0.9
	s.lp.x[s.lp_col_of_var[lit_var(b)]] = 0.5
	s.lp.x[s.lp_col_of_var[lit_var(c)]] = 1
	s.lp.x[s.lp_col_of_int[x]] = 0.5
	v, ok := lp_branch_pick(&s)
	testing.expect(t, ok && v == lit_var(b) && s.lp_refresh)
	s.lp_refresh = false
	s.lp.x[s.lp_col_of_var[lit_var(a)]] = 0
	s.lp.x[s.lp_col_of_var[lit_var(b)]] = 0
	v, ok = lp_branch_pick(&s)
	testing.expect(t, ok && v == lit_var(c) && !s.lp_refresh)
	_, ok = lp_branch_pick(&s)
	testing.expect(t, !ok)
}
