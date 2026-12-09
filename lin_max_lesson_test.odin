package loki

import "core:testing"

@(test)
lin_max_signed_bounds :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, -7, 3)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	lo, hi := max_view_bounds(&s, Max_View{x, -1})
	testing.expect_value(t, lo, -3)
	testing.expect_value(t, hi, 7)
}

@(test)
lin_max_bound_literals :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var_from_values(&m, {0, 2, 5, 9})
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	upper := max_upper_literal(&s, Max_View{x, 1}, 4)
	testing.expect(t, upper != NO_LITERAL)
	testing.expect(t, lit_is_neg(upper))
	testing.expect_value(t, s.bound_of[lit_var(upper)].value, 5)
	lower := max_upper_literal(&s, Max_View{x, -1}, -3)
	testing.expect(t, lower == lit_not(upper))
	testing.expect(t, max_upper_literal(&s, Max_View{x, 1}, 9) == NO_LITERAL)
}

@(test)
lin_max_root_bounds :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 3)
	y := new_int_var(&m, 0, 5)
	z := new_int_var_from_values(&m, {0, 2, 6, 9})
	max_add(&m, Max_View{z, 1}, {Max_View{x, 1}, Max_View{y, 1}})

	a := new_int_var(&m, 2, 8)
	b := new_int_var(&m, 4, 9)
	low := new_int_var(&m, 0, 10)
	max_add(&m, Max_View{low, -1}, {Max_View{a, -1}, Max_View{b, -1}})

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect(t, !s.proven_unsat && propagate(&s) == NO_REASON)
	testing.expect_value(t, s.int_ub[z], 2)
	testing.expect_value(t, s.int_lb[low], 2)
	testing.expect_value(t, s.decisions, 0)
}

@(test)
lin_max_candidate_and_tie :: proc(t: ^testing.T) {
	for cap in 3 ..= 4 {
		m: Model
		defer model_destroy(&m)
		x := new_int_var(&m, 0, cap)
		y := new_int_var(&m, 0, 5)
		z := new_int_var(&m, 4, 10)
		max_add(&m, Max_View{z, 1}, {Max_View{x, 1}, Max_View{y, 1}})
		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		testing.expect(t, !s.proven_unsat && propagate(&s) == NO_REASON)
		testing.expect_value(t, s.int_lb[y], 4 if cap == 3 else 0)
	}
}

@(test)
lin_max_conflict_at_root :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 3)
	z := new_int_var(&m, 4, 10)
	max_add(&m, Max_View{z, 1}, {Max_View{x, 1}})
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect(t, s.proven_unsat)
}

@(test)
lin_max_old_bound :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 10)
	lo := int_ge(&m, x, 2)
	hi := int_ge(&m, x, 5)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	assign(&s, lo, NO_REASON)
	testing.expect(t, propagate(&s) == NO_REASON)
	before := len(s.trail)
	assign(&s, hi, NO_REASON)
	testing.expect(t, propagate(&s) == NO_REASON)
	max_add_bound_reason(&s, Max_View{x, -1}, true, before)
	testing.expect_value(t, len(s.explain_buffer), 1)
	if len(s.explain_buffer) == 1 {
		testing.expect(t, s.explain_buffer[0] == lit_not(lo))
	}
}

@(test)
lin_max_guarded_reason :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 3)
	y := new_int_var(&m, 0, 5)
	z := new_int_var(&m, 4, 10)
	guard := begin_rule(&m, "maximum")
	max_add(&m, Max_View{z, 1}, {Max_View{x, 1}, Max_View{y, 1}})
	end_rule(&m)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect_value(t, s.int_ub[z], 10)
	new_decision_level(&s)
	assign(&s, guard, NO_REASON)
	testing.expect(t, propagate(&s) == NO_REASON)
	testing.expect_value(t, s.int_lb[y], 4)
	if i := s.int_lb_entry[y]; i >= 0 {
		head := s.trail[s.int_trail[i].pos]
		clause := reason_lits(&s, lit_var(head))
		testing.expect_value(t, len(clause), 2)
		if len(clause) == 2 {
			testing.expect(t, clause[0] == head && clause[1] == lit_not(guard))
		}
	}
}

@(test)
lin_max_checker_ignores_live_bounds :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 3)
	z := new_int_var(&m, 0, 10)
	head := int_le(&m, z, 3)
	guard := new_bool_var(&m)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	c := Int_Max{Max_View{z, 1}, {Max_View{x, 1}}, guard}
	testing.expect(t, max_reason_implied(&s, c, {head, lit_not(guard)}))
	testing.expect(t, !max_reason_implied(&s, c, {head}))
	testing.expect(t, !max_reason_implied(&s, c, {lit_not(guard)}))
}

@(test)
lin_max_target_and_conflict_reasons :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 8)
	y := new_int_var(&m, 0, 8)
	z := new_int_var(&m, 0, 10)
	x_cap := int_le(&m, x, 3)
	y_cap := int_le(&m, y, 5)
	z_floor := int_ge(&m, z, 6)
	guard := begin_rule(&m, "maximum")
	max_add(&m, Max_View{z, 1}, {Max_View{x, 1}, Max_View{y, 1}})
	end_rule(&m)

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	new_decision_level(&s)
	assign(&s, x_cap, NO_REASON)
	assign(&s, y_cap, NO_REASON)
	testing.expect(t, propagate(&s) == NO_REASON)
	new_decision_level(&s)
	assign(&s, guard, NO_REASON)
	testing.expect(t, propagate(&s) == NO_REASON)
	upper := s.trail[s.int_trail[s.int_ub_entry[z]].pos]
	testing.expect(t, upper == lit_not(z_floor))
	reason := reason_lits(&s, lit_var(upper))
	testing.expect_value(t, len(reason), 4)
	for q in reason[1:] {
		testing.expect(t, s.trail_pos[lit_var(q)] < s.trail_pos[lit_var(upper)])
	}

	backtrack(&s, 1)
	new_decision_level(&s)
	assign(&s, z_floor, NO_REASON)
	assign(&s, guard, NO_REASON)
	conflict := propagate(&s)
	if testing.expect(t, conflict == MAX_REASON) {
		testing.expect_value(t, len(conflict_lits(&s, conflict)), 4)
	}
}

@(test)
lin_max_public_random_models :: proc(t: ^testing.T) {
	seed: u32 = 20261209
	next :: proc(seed: ^u32) -> int {
		seed^ = 1664525 * seed^ + 1013904223
		return int((seed^ >> 16) % 9) - 4
	}
	for i in 0 ..< 72 {
		m: Model
		defer model_destroy(&m)
		a, b, fixed := next(&seed), next(&seed), next(&seed)
		if i % 2 == 0 {
			fixed = max(a, b) if i % 3 == 0 else min(a, b) if i % 3 == 1 else abs(a)
		}
		x := new_int_var(&m, a, a)
		y := new_int_var(&m, b, b)
		z := new_int_var(&m, fixed, fixed)
		want: int
		switch i % 3 {
		case 0:
			add_max_equality(&m, z, {x, y, x})
			want = max(a, b)
		case 1:
			add_min_equality(&m, z, {x, y, x})
			want = min(a, b)
		case:
			add_abs_equality(&m, z, x)
			want = abs(a)
		}
		search := Search {
			presolve = i % 2 == 0,
		}
		result, _, solution := model_minimize(&m, {vars = {z}}, search = &search)
		defer delete(solution)
		if !testing.expectf(
			t,
			(result == .Sat) == (fixed == want),
			"case %d: %v, want %v",
			i,
			result,
			fixed == want,
		) {
			return
		}
		if result == .Sat {
			testing.expect(t, formula_satisfied(m.formula, solution))
		}
	}
}
