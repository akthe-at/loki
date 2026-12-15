package capi

import "core:mem"
import "core:testing"

// track makes this thread's exported procs allocate through a tracking
// allocator; untrack checks that everything was freed and stops tracking.
@(private = "file")
track :: proc(t: ^mem.Tracking_Allocator) {
	mem.tracking_allocator_init(t, context.allocator)
	capi_allocator = mem.tracking_allocator(t)
}

@(private = "file")
untrack :: proc(t: ^testing.T, track: ^mem.Tracking_Allocator) {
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

@(test)
capi_numbers_variables_from_one :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	track(&tr)
	defer untrack(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	// The leak checks only mean something if the tracker sees loki's memory.
	testing.expect(t, len(tr.allocation_map) > 0, "capi_allocator isn't used")
	testing.expect_value(t, loki_new_bool(h), 1)
	testing.expect_value(t, loki_new_bool(h), 2)
	testing.expect_value(t, loki_new_bool(h), 3)
}

@(test)
capi_solves_and_reads_values :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	track(&tr)
	defer untrack(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	a := loki_new_bool(h)
	b := loki_new_bool(h)
	testing.expect_value(t, clause(h, a, b), OK)
	testing.expect_value(t, clause(h, -a), OK)

	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect_value(t, loki_value(h, a), 0)
	testing.expect_value(t, loki_value(h, -a), 1)
	testing.expect_value(t, loki_value(h, b), 1)
	testing.expect_value(t, loki_value(h, -b), 0)

	// Solving again replaces the old solution, and frees it.
	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect_value(t, loki_value(h, b), 1)

	testing.expect_value(t, clause(h, -b), OK)
	testing.expect_value(t, loki_solve(h), UNSAT)
	testing.expect_value(t, loki_value(h, b), ERR_NO_SOLUTION)
}

@(test)
capi_refuses_bad_literals :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	track(&tr)
	defer untrack(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	a := loki_new_bool(h)
	b := loki_new_bool(h)

	for bad in ([]i32{0, 3, -3, max(i32), min(i32)}) {
		testing.expectf(t, clause(h, a, bad) == ERR_LITERAL, "literal %d accepted", bad)
		testing.expectf(t, clause(h, bad, b) == ERR_LITERAL, "literal %d accepted", bad)
	}
	testing.expect_value(t, len(h.model.formula.clauses), 0)

	// Nothing was added, so the model is still satisfiable.
	testing.expect_value(t, loki_solve(h), SAT)
	for bad in ([]i32{0, 3, -3, min(i32)}) {
		testing.expectf(t, loki_value(h, bad) == ERR_LITERAL, "value of %d", bad)
	}
}

@(test)
capi_refuses_null_and_negative_counts :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	track(&tr)
	defer untrack(t, &tr)

	testing.expect_value(t, loki_new_bool(nil), ERR_NULL)
	testing.expect_value(t, loki_add_clause(nil, nil, 0), ERR_NULL)
	testing.expect_value(t, loki_solve(nil), ERR_NULL)
	testing.expect_value(t, loki_value(nil, 1), ERR_NULL)
	loki_model_free(nil)

	h := loki_model_new()
	defer loki_model_free(h)
	a := loki_new_bool(h)
	lits := [1]i32{a}
	testing.expect_value(t, loki_add_clause(h, &lits[0], -1), ERR_COUNT)
	testing.expect_value(t, loki_add_clause(h, nil, 1), ERR_NULL)
	testing.expect_value(t, len(h.model.formula.clauses), 0)

	// n == 0 may pass NULL: the empty clause, which nothing satisfies.
	testing.expect_value(t, loki_add_clause(h, nil, 0), OK)
	testing.expect_value(t, loki_solve(h), UNSAT)
}

@(test)
capi_changes_drop_the_solution :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	track(&tr)
	defer untrack(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	a := loki_new_bool(h)
	testing.expect_value(t, loki_value(h, a), ERR_NO_SOLUTION)

	testing.expect_value(t, loki_solve(h), SAT)
	_ = loki_new_bool(h)
	testing.expect_value(t, loki_value(h, a), ERR_NO_SOLUTION)

	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect_value(t, clause(h, a), OK)
	testing.expect_value(t, loki_value(h, a), ERR_NO_SOLUTION)

	// A refused clause changes nothing, so the solution stays.
	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect_value(t, clause(h, 0), ERR_LITERAL)
	testing.expect_value(t, loki_value(h, a), 1)
}

@(test)
capi_copies_the_callers_literals :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	track(&tr)
	defer untrack(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	a := loki_new_bool(h)
	lits := [1]i32{-a}
	testing.expect_value(t, loki_add_clause(h, &lits[0], 1), OK)
	lits[0] = a // the caller reuses its array: the model must not see it

	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect_value(t, loki_value(h, a), 0)
}

@(test)
capi_stops_before_int32_runs_out :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	track(&tr)
	defer untrack(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	h.model.formula.num_vars = u32(max(i32)) - 1
	testing.expect_value(t, loki_new_bool(h), max(i32))
	testing.expect_value(t, loki_new_bool(h), ERR_LIMIT)
	testing.expect_value(t, h.model.formula.num_vars, u32(max(i32)))
	h.model.formula.num_vars = 0 // nothing was made for those variables
}

@(test)
capi_constraint_inputs_are_borrowed :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	track(&tr)
	defer untrack(t, &tr)
	h := loki_model_new()
	defer loki_model_free(h)
	xs := [2]i32{loki_new_int(h, 0, 1), loki_new_int(h, 0, 1)}
	finals := [1]i32{1}
	edges := [2]Transition{{0, 0, 1}, {1, 1, 2}}
	apply := proc(h: ^Handle, xs, finals: [^]i32, edges: [^]Transition) -> i32 {
		return loki_add_automaton(h, xs, 2, 2, 0, finals, 1, edges, 2)
	}
	testing.expect_value(t, apply(h, &xs[0], &finals[0], &edges[0]), ERR_ARGUMENT)
	edges[1].to = 1
	testing.expect_value(t, apply(h, &xs[0], &finals[0], &edges[0]), OK)
	testing.expect_value(t, loki_add_all_different(h, &xs[0], 2), OK)
	xs[1], finals[0], edges[1].value = xs[0], 0, 0
	testing.expect_value(t, loki_solve(h), SAT)
	value: i64
	testing.expect_value(t, loki_int_value(h, 1, &value), OK)
	testing.expect_value(t, value, 1)
}
