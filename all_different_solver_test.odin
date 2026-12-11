package loki

import "core:testing"

@(test)
all_different_solver_tightens_both_bounds_at_root :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_int_var(&m, 1, 2)
	b := new_int_var(&m, 1, 2)
	c := new_int_var_from_values(&m, {1, 2, 4})
	add_all_different(&m, {a, b, c})

	d := new_int_var(&m, 2, 3)
	e := new_int_var(&m, 2, 3)
	f := new_int_var_from_values(&m, {0, 2, 3})
	add_all_different(&m, {d, e, f})

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect(t, !s.proven_unsat && propagate(&s) == NO_REASON)
	testing.expect_value(t, s.int_lb[c], 4)
	testing.expect_value(t, s.int_ub[f], 0)
	testing.expect_value(t, s.decisions, 0)
}

@(test)
all_different_solver_waits_for_rule :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_int_var(&m, 1, 2)
	b := new_int_var(&m, 1, 2)
	c := new_int_var(&m, 1, 3)
	guard := begin_rule(&m, "different workers")
	add_all_different(&m, {a, b, c})
	end_rule(&m)

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect(t, !s.proven_unsat && propagate(&s) == NO_REASON)
	testing.expect_value(t, s.int_lb[c], 1)
	for _ in 0 ..< 2 {
		new_decision_level(&s)
		assign(&s, guard, NO_REASON)
		testing.expect(t, propagate(&s) == NO_REASON)
		testing.expect_value(t, s.int_lb[c], 3)
		entry := s.int_lb_entry[c]
		if testing.expect(t, entry >= 0) {
			head := s.trail[s.int_trail[entry].pos]
			clause := reason_lits(&s, lit_var(head))
			if testing.expect_value(t, len(clause), 2) {
				testing.expect_value(t, clause[0], head)
				testing.expect_value(t, clause[1], lit_not(guard))
				all_diff_test_check_clause(t, &s, clause, guard)
			}
		}
		backtrack(&s, 0)
		testing.expect_value(t, s.int_lb[c], 1)
	}
}

// Check the clause against the original domains without solver propagation.
@(private = "file")
all_diff_test_check_clause :: proc(
	t: ^testing.T,
	s: ^Solver,
	clause: []Literal,
	guard := NO_LITERAL,
) {
	domains := s.formula.int_domains
	for enabled in ([2]bool{false, true}) {
		if !enabled && guard == NO_LITERAL {
			continue
		}
		for a in dom_min(domains[0]) ..= dom_max(domains[0]) {
			for b in dom_min(domains[1]) ..= dom_max(domains[1]) {
				for c in dom_min(domains[2]) ..= dom_max(domains[2]) {
					if enabled && (a == b || a == c || b == c) {
						continue
					}
					values := [3]int{a, b, c}
					satisfied := false
					for lit in clause {
						if guard != NO_LITERAL && lit_var(lit) == lit_var(guard) {
							satisfied ||= enabled == (lit == guard)
							continue
						}
						bound := s.bound_of[lit_var(lit)]
						if !testing.expect(t, bound.x >= 0 && bound.x < 3) {
							return
						}
						satisfied ||=
							(values[bound.x] >= bound.value) == (lit == lit_pos(lit_var(lit)))
					}
					testing.expectf(
						t,
						satisfied,
						"reason excludes valid assignment %v (rule active: %v)",
						values,
						enabled,
					)
				}
			}
		}
	}
}

@(test)
all_different_solver_wakes_on_bounds_and_explains :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_int_var(&m, 1, 3)
	b := new_int_var(&m, 1, 3)
	c := new_int_var(&m, 1, 3)
	all_diff_add(&m, {a, b, c})
	a_cap := int_le(&m, a, 2)
	b_cap := int_le(&m, b, 2)
	c_cap := int_le(&m, c, 2)

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect(t, !s.proven_unsat && propagate(&s) == NO_REASON)
	new_decision_level(&s)
	assign(&s, a_cap, NO_REASON)
	assign(&s, b_cap, NO_REASON)
	testing.expect(t, propagate(&s) == NO_REASON)
	testing.expect_value(t, s.int_lb[c], 3)
	head := lit_not(c_cap)
	testing.expect_value(t, s.reasons[lit_var(head)], ALL_DIFF_REASON)
	reason := reason_lits(&s, lit_var(head))
	testing.expect_value(t, len(reason), 3)
	all_diff_test_check_clause(t, &s, reason)

	backtrack(&s, 0)
	testing.expect_value(t, s.int_lb[c], 1)
	new_decision_level(&s)
	assign(&s, a_cap, NO_REASON)
	assign(&s, b_cap, NO_REASON)
	assign(&s, c_cap, NO_REASON)
	conflict := propagate(&s)
	if testing.expect_value(t, conflict, ALL_DIFF_REASON) {
		clause := conflict_lits(&s, conflict)
		testing.expect_value(t, len(clause), 3)
		all_diff_test_check_clause(t, &s, clause)
	}
}
