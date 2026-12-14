#+private
package loki

import "core:testing"

@(test)
initial_rounding_distance :: proc(t: ^testing.T) {
	s: Solver
	defer delete(s.lp_cols)
	// Never include the integer slack in the Boolean distance.
	append(&s.lp_cols, LP_Col{x = 0})
	for i in 0 ..< 4 {
		append(&s.lp_cols, LP_Col{x = -1, v = Var(i)})
	}
	point := [5]f64{0.5, 0.25, 0.75, 0.25, 0.75}
	s.lp.x = point[:]
	s.check_rounding = true
	initial_rounding(&s)
	testing.expect(t, s.lp_phase && !s.check_rounding && s.search_work == 5)
	point[4] = 0.5
	s.lp_phase = false
	s.check_rounding = true
	initial_rounding(&s)
	testing.expect(t, !s.lp_phase && !s.check_rounding && s.search_work == 10)
}

@(test)
initial_activity_order :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	c := new_bool_var(&m)
	d := new_bool_var(&m)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	g := Goal {
		lits    = {a, b, lit_not(b), c, d},
		weights = {1, 5, 5, -3, 2},
	}
	before := deterministic_time(&s)
	use_lp := initial_search(&s, &m, g, .Coefficients)
	testing.expect(t, !use_lp && deterministic_time(&s) > before)
	testing.expect(t, heap_valid(&s.order, s.activity[:]))
	testing.expect(t, s.activity[lit_var(c)] < s.var_inc)
	for l in ([4]Literal{c, d, a, b}) {
		v, ok := pick_unassigned(&s)
		testing.expect(t, ok && v == lit_var(l))
	}
}
