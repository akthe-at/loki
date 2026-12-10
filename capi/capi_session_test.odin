package capi

import "core:mem"
import "core:testing"

@(private = "file")
begin_tracking :: proc(t: ^mem.Tracking_Allocator) {
	mem.tracking_allocator_init(t, context.allocator)
	capi_allocator = mem.tracking_allocator(t)
}

@(private = "file")
end_tracking :: proc(t: ^testing.T, track: ^mem.Tracking_Allocator) {
	capi_allocator = {}
	testing.expectf(
		t,
		len(track.allocation_map) == 0,
		"%d allocations not freed",
		len(track.allocation_map),
	)
	testing.expectf(t, len(track.bad_free_array) == 0, "%d bad frees", len(track.bad_free_array))
	mem.tracking_allocator_destroy(track)
}

@(private = "file")
clause :: proc(h: ^Handle, lits: ..i32) -> i32 {
	return loki_add_clause(h, raw_data(lits), i32(len(lits)))
}

@(private = "file")
assuming :: proc(h: ^Handle, lits: ..i32) -> i32 {
	return loki_solve_assuming(h, raw_data(lits), i32(len(lits)), nil)
}

@(test)
capi_rules_name_what_clashes :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	a := loki_new_bool(h)
	b := loki_new_bool(h)

	testing.expect_value(t, loki_end_rule(h), ERR_ARGUMENT)
	testing.expect_value(t, loki_begin_rule(h, nil), ERR_NULL)
	weekend := loki_begin_rule(h, "weekend off")
	testing.expect(t, weekend > b, "a rule's label is a new variable")
	testing.expect_value(t, loki_begin_rule(h, "nested"), ERR_ARGUMENT)
	testing.expect_value(t, clause(h, -a), OK)
	testing.expect_value(t, loki_end_rule(h), OK)

	testing.expect_value(t, loki_begin_rule(h, "cover saturday"), weekend + 1)
	lits := []i32{a, b}
	weights := []i64{2, 1}
	testing.expect_value(t, loki_add_linear(h, raw_data(lits), raw_data(weights), 2, GE, 2), OK)
	testing.expect_value(t, loki_end_rule(h), OK)
	testing.expect_value(t, loki_begin_rule(h, "b off"), weekend + 2)
	testing.expect_value(t, clause(h, -b), OK)
	testing.expect_value(t, loki_end_rule(h), OK)

	// No solve yet: nothing to explain.
	testing.expect_value(t, loki_broken_rules(h), ERR_NO_SOLUTION)
	testing.expect(t, loki_broken_rule(h, 0) == nil)

	// 2a + b >= 2 needs a, whatever b is: "weekend off" and "cover saturday"
	// clash, and "b off" has no part in it.
	testing.expect_value(t, loki_solve(h), UNSAT)
	testing.expect_value(t, loki_broken_rules(h), 2)
	names: [dynamic]string
	defer delete(names)
	for i in 0 ..< loki_broken_rules(h) {
		append(&names, string(loki_broken_rule(h, i)))
	}
	testing.expectf(
		t,
		len(names) == 2 &&
		(names[0] == "weekend off" && names[1] == "cover saturday" ||
				names[1] == "weekend off" && names[0] == "cover saturday"),
		"broken %v, want weekend off and cover saturday",
		names,
	)
	testing.expect(t, loki_broken_rule(h, 2) == nil)
	testing.expect(t, loki_broken_rule(h, -1) == nil)
	testing.expect_value(t, string(loki_last_error(h)), "loki_broken_rule: no broken rule -1 of 2")
	testing.expect_value(t, loki_failed(h, weekend), 1)
	testing.expect_value(t, loki_failed(h, weekend + 2), 0)
}

@(test)
capi_assumptions :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	a := loki_new_bool(h)
	b := loki_new_bool(h)
	c := loki_new_bool(h)
	testing.expect_value(t, clause(h, -a, -b), OK) // not both

	testing.expect_value(t, assuming(h, a), SAT)
	testing.expect_value(t, loki_value(h, b), 0)
	testing.expect_value(t, loki_failed(h, a), ERR_NO_SOLUTION)
	testing.expect_value(t, assuming(h, b), SAT)
	testing.expect_value(t, loki_value(h, a), 0)

	testing.expect_value(t, assuming(h, a, c, b), UNSAT)
	testing.expect_value(t, loki_failed(h, a), 1)
	testing.expect_value(t, loki_failed(h, b), 1)
	testing.expect_value(t, loki_failed(h, c), 0) // c isn't to blame
	testing.expect_value(t, loki_failed(h, 9), ERR_LITERAL)
	testing.expect_value(t, loki_broken_rules(h), 0)
	testing.expect_value(t, loki_value(h, a), ERR_NO_SOLUTION)

	// Assumptions last one solve only.
	testing.expect_value(t, loki_solve(h), SAT)
	bad := []i32{a, 0}
	testing.expect_value(t, loki_solve_assuming(h, raw_data(bad), 2, nil), ERR_LITERAL)
	testing.expect_value(t, loki_value(h, c) >= 0, true) // the refused call kept the solution
	testing.expect_value(t, loki_solve_assuming(h, nil, 1, nil), ERR_NULL)
	testing.expect_value(t, loki_solve_assuming(h, nil, -1, nil), ERR_COUNT)
	testing.expect_value(t, loki_solve_assuming(nil, nil, 0, nil), ERR_NULL)
}

// The solver is kept while the model is unchanged, and remade when it changes.
@(test)
capi_solver_is_kept_until_a_change :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	a := loki_new_bool(h)
	b := loki_new_bool(h)
	testing.expect_value(t, clause(h, a, b), OK)

	testing.expect_value(t, loki_solve(h), SAT)
	first := &h.solver.?
	testing.expect_value(t, assuming(h, -a), SAT)
	testing.expect_value(t, assuming(h, -b), SAT)
	testing.expect(t, first.conflicts >= 0 && &h.solver.? == first)
	before := h.solver_size

	testing.expect_value(t, clause(h, -a), OK)
	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect(t, h.solver_size != before, "a new clause didn't remake the solver")
	testing.expect_value(t, loki_value(h, b), 1)

	// A hint remakes it too, so the solver tries it.
	before = h.solver_size
	testing.expect_value(t, loki_add_hint(h, -b), OK)
	testing.expect_value(t, loki_value(h, b), 1) // a hint keeps the solution
	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect(t, h.solver_size != before, "a hint didn't remake the solver")

	// Integers: reading a value can add literals, which remakes it next time.
	x := loki_new_int(h, 0, 9)
	vars := []i32{x}
	testing.expect_value(t, loki_add_int_linear(h, raw_data(vars), nil, 1, GE, 4), OK)
	for _ in 0 ..< 3 {
		testing.expect_value(t, loki_solve(h), SAT)
		v: i64
		testing.expect_value(t, loki_int_value(h, x, &v), OK)
		testing.expect(t, v >= 4)
	}
}

@(test)
capi_hints_are_tried_first :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	lits: [20]i32
	for &l in lits {
		l = loki_new_bool(h)
	}
	x := loki_new_int(h, 0, 100)
	// Any assignment works: a hinted one comes back as it is.
	for l, i in lits {
		testing.expect_value(t, loki_add_hint(h, l if i % 3 == 0 else -l), OK)
	}
	testing.expect_value(t, loki_add_int_hint(h, x, 37), OK)
	testing.expect_value(t, loki_solve(h), SAT)
	for l, i in lits {
		testing.expectf(
			t,
			loki_value(h, l) == (1 if i % 3 == 0 else 0),
			"variable %d ignored its hint",
			l,
		)
	}
	v: i64
	testing.expect_value(t, loki_int_value(h, x, &v), OK)
	testing.expect_value(t, v, 37)

	testing.expect_value(t, loki_add_hint(h, 0), ERR_LITERAL)
	testing.expect_value(t, loki_add_hint(h, 99), ERR_LITERAL)
	testing.expect_value(t, loki_add_int_hint(h, 5, 1), ERR_INT_VAR)
	testing.expect_value(t, loki_add_hint(nil, 1), ERR_NULL)
}

@(test)
capi_minimize_lex :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	// Three shifts, two people: cover at least two shifts. First fewest
	// shifts for ann, then most for bob (negated).
	ann := [3]i32{loki_new_bool(h), loki_new_bool(h), loki_new_bool(h)}
	bob := [3]i32{loki_new_bool(h), loki_new_bool(h), loki_new_bool(h)}
	covered: [3]i32
	for i in 0 ..< 3 {
		covered[i] = loki_new_bool(h)
		testing.expect_value(t, clause(h, -covered[i], ann[i], bob[i]), OK)
		testing.expect_value(t, clause(h, -ann[i], -bob[i]), OK) // one per shift
	}
	testing.expect_value(t, loki_add_linear(h, raw_data(covered[:]), nil, 3, GE, 2), OK)
	testing.expect_value(t, loki_add_linear(h, raw_data(bob[:]), nil, 3, LE, 1), OK) // bob works one

	minus := [3]i64{-1, -1, -1}
	goals := [2]Goal {
		{lits = raw_data(ann[:]), n_lits = 3},
		{lits = raw_data(bob[:]), weights = raw_data(minus[:]), n_lits = 3},
	}
	testing.expect_value(t, loki_minimize_lex(h, raw_data(goals[:]), 2, nil), SAT)
	v: i64
	testing.expect_value(t, loki_goal_value(h, 0, &v), OK)
	testing.expect_value(t, v, 1) // bob covers one, ann the other
	testing.expect_value(t, loki_goal_value(h, 1, &v), OK)
	testing.expect_value(t, v, -1)
	testing.expect_value(t, loki_objective_value(h, &v), OK)
	testing.expect_value(t, v, 1)
	testing.expect_value(t, loki_optimal(h), 1)
	testing.expect_value(t, loki_goal_value(h, 2, &v), ERR_ARGUMENT)
	testing.expect_value(t, loki_goal_value(h, -1, &v), ERR_ARGUMENT)

	// A single objective has one goal.
	testing.expect_value(t, loki_minimize(h, raw_data(ann[:]), nil, 3, nil, nil, 0), SAT)
	testing.expect_value(t, loki_goal_value(h, 1, &v), ERR_ARGUMENT)

	// Bad calls change nothing.
	testing.expect_value(t, loki_minimize_lex(h, nil, 0, nil), ERR_ARGUMENT)
	testing.expect_value(t, loki_minimize_lex(h, nil, 1, nil), ERR_NULL)
	testing.expect_value(t, loki_minimize_lex(h, raw_data(goals[:]), -1, nil), ERR_COUNT)
	bad_lit := [1]i32{99}
	bad := [2]Goal{goals[0], {lits = raw_data(bad_lit[:]), n_lits = 1}}
	testing.expect_value(t, loki_minimize_lex(h, raw_data(bad[:]), 2, nil), ERR_LITERAL)
	big := [3]i64{max(i64), 1, 1}
	bad[1] = {
		lits    = raw_data(ann[:]),
		weights = raw_data(big[:]),
		n_lits  = 3,
	}
	testing.expect_value(t, loki_minimize_lex(h, raw_data(bad[:]), 2, nil), ERR_OVERFLOW)
	testing.expect_value(t, loki_goal_value(h, 0, &v), OK) // still the last solution
}
