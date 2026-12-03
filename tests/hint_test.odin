package tests

import loki ".."
import "core:testing"

// Free variables take their hinted values. Without hints the solver tries
// true first, so a false hint is the one that shows.
@(test)
hint_sets_a_boolean_first :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_bool_var(&m)
	y := loki.new_bool_var(&m)
	z := loki.new_bool_var(&m)
	free := loki.new_bool_var(&m)
	loki.add_hint(&m, x, false)
	loki.add_hint(&m, loki.lit_not(y), true) // ¬y true: y false
	loki.add_hint(&m, z, true)
	loki.add_hint(&m, z, false) // the later hint wins
	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, !solution[loki.lit_var(x)])
	testing.expect(t, !solution[loki.lit_var(y)])
	testing.expect(t, !solution[loki.lit_var(z)])
	testing.expect(t, solution[loki.lit_var(free)]) // unhinted: true first
}

// An integer aims at its hint first, ahead of the LP's value and its lower
// bound. A hint the domain doesn't allow is left alone.
@(test)
hint_sets_an_integer_first :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 100)
	y := loki.new_int_var(&m, 0, 100)
	z := loki.new_int_var_from_values(&m, {1, 5, 9})
	w := loki.new_int_var(&m, 0, 100)
	loki.add_int_linear(&m, {x, y, z, w}, {1, 1, 1, 1}, .Le, 250)
	loki.add_hint(&m, x, 37)
	loki.add_hint(&m, y, 10)
	loki.add_hint(&m, y, 99) // the later hint wins
	loki.add_hint(&m, z, 7) // not a value of z: z ends up at a value it has
	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, loki.int_value(&m, x, solution), 37)
	testing.expect_value(t, loki.int_value(&m, y, solution), 99)
	zv := loki.int_value(&m, z, solution)
	testing.expectf(t, zv == 1 || zv == 5 || zv == 9, "z = %d", zv)
	testing.expect_value(t, loki.int_value(&m, w, solution), 0) // unhinted: low first
}

// A hint is only a start: a hint the constraints forbid gives way.
@(test)
hint_gives_way_to_constraints :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_bool_var(&m)
	loki.add_clause(&m, loki.lit_not(x))
	loki.add_hint(&m, x, true)
	v := loki.new_int_var(&m, 0, 10)
	loki.add_int_linear(&m, {v}, {1}, .Le, 3)
	loki.add_hint(&m, v, 8)
	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, !solution[loki.lit_var(x)])
	testing.expect(t, loki.int_value(&m, v, solution) <= 3)
}

@(test)
hint_reaches_model_explain :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_bool_var(&m)
	loki.add_hint(&m, x, false)
	result, solution, broken := loki.model_explain(&m)
	defer delete(solution)
	defer delete(broken)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, !solution[loki.lit_var(x)])
}

// Minimizing from a hinted optimum: the first solution is the hint, and the
// next round only has to prove nothing is cheaper. Unhinted, the first
// solution takes everything (true first) and costs 18.
@(test)
hint_starts_the_optimization :: proc(t: ^testing.T) {
	for hinted in ([2]bool{true, false}) {
		m: loki.Model
		x: [6]loki.Literal
		for &l in x {
			l = loki.new_bool_var(&m)
		}
		for i in 0 ..< 3 {
			loki.add_clause(&m, x[2 * i], x[2 * i + 1]) // one of each pair
		}
		if hinted {
			for l, i in x {
				loki.add_hint(&m, l, i % 2 == 1) // the cheap one of each pair
			}
		}
		seen: Seen
		search := loki.Search {
			on_solution   = record,
			data          = &seen,
			max_conflicts = 10_000, // backstop
		}
		weights := []int{5, 1, 5, 1, 5, 1}
		result, cost, solution := loki.model_minimize(
			&m,
			{lits = x[:], weights = weights},
			context.allocator,
			&search,
		)
		testing.expect_value(t, result, loki.Result.Sat)
		testing.expect_value(t, cost, 3)
		testing.expect(t, search.optimal)
		if testing.expect(t, len(seen.costs) > 0) {
			testing.expectf(
				t,
				(seen.costs[0] == 3) == hinted,
				"hinted %v: first solution costs %d",
				hinted,
				seen.costs[0],
			)
		}
		delete(seen.costs)
		delete(solution)
		loki.model_destroy(&m)
	}
}

// Literals the model made about an integer agree with its hint: [x >= 8]
// and [x == 5], tried true first otherwise, would set x to 8 or 5 before
// the hint was ever asked.
@(test)
hint_wins_over_the_integers_own_literals :: proc(t: ^testing.T) {
	for kind in 0 ..< 3 {
		m: loki.Model
		x := loki.new_int_var(&m, 0, 10)
		switch kind {
		case 0:
			_ = loki.int_ge(&m, x, 8)
		case 1:
			_ = loki.int_eq(&m, x, 5)
		case 2:
			_ = loki.int_le(&m, x, 1) // [x <= 1] is not [x >= 2], which tried true would keep x off 0
		}
		want := 2 if kind < 2 else 0
		loki.add_hint(&m, x, want)
		result, solution := loki.model_solve(&m)
		testing.expect_value(t, result, loki.Result.Sat)
		got := loki.int_value(&m, x, solution)
		testing.expectf(t, got == want, "kind %d: x = %d, hinted %d", kind, got, want)
		delete(solution)
		loki.model_destroy(&m)
	}
}

// The solver's own phase calls, without a model: an integer's phase also sets
// its bound literals, made before or after, and a phase set after a Sat
// solve isn't undone by that solution.
@(test)
solver_phases_win_over_bound_literals_and_old_solutions :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 10)
	_ = loki.int_ge(&m, x, 8) // [x >= 8], tried true first
	b := loki.new_bool_var(&m)

	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	loki.solver_set_int_phase(&s, x, 2)
	testing.expect_value(t, loki.solve(&s), loki.Result.Sat)
	testing.expect_value(t, s.int_lb[x], 2)
	testing.expect_value(t, s.values[loki.lit_var(b)], loki.LBool.True) // unset: true first

	// After Sat, with x = 2 and b true still on the trail. One call at a
	// time: each takes the solver back to level 0, which would hide whether
	// the other does.
	loki.solver_set_phase(&s, loki.lit_not(b))
	testing.expect_value(t, loki.solve(&s), loki.Result.Sat)
	testing.expect_value(t, s.values[loki.lit_var(b)], loki.LBool.False)
	testing.expect_value(t, s.int_lb[x], 2)

	loki.solver_set_int_phase(&s, x, 9)
	testing.expect_value(t, loki.solve(&s), loki.Result.Sat)
	testing.expect_value(t, s.int_lb[x], 9)
	testing.expect_value(t, s.values[loki.lit_var(b)], loki.LBool.False)
}

// Search.lp_phase reaches the solver: the hint says a is false, the LP's
// optimum says true (minimizing 5 * ¬a). With lp_phase the first solution
// takes the LP's side and costs 0; without, the hint's, and costs 5.
@(test)
search_lp_phase :: proc(t: ^testing.T) {
	for on in ([2]bool{false, true}) {
		m: loki.Model
		a := loki.new_bool_var(&m)
		b := loki.new_bool_var(&m)
		loki.add_clause(&m, a, b)
		loki.add_hint(&m, a, false)
		seen: Seen
		search := loki.Search {
			on_solution   = record,
			data          = &seen,
			max_conflicts = 1000, // backstop
			lp_phase      = on,
			no_lns        = true,
		}
		result, cost, solution := loki.model_minimize(
			&m,
			{lits = {loki.lit_not(a)}, weights = {5}},
			context.allocator,
			&search,
		)
		testing.expect_value(t, result, loki.Result.Sat)
		testing.expect_value(t, cost, 0)
		if testing.expect(t, len(seen.costs) > 0) {
			testing.expectf(
				t,
				(seen.costs[0] == 0) == on,
				"lp_phase %v: first solution costs %d",
				on,
				seen.costs[0],
			)
		}
		delete(seen.costs)
		delete(solution)
		loki.model_destroy(&m)
	}
}

// Search.lp_root = .Full_Guided turns the LP-guided phase on: as in
// search_lp_phase, the first solution takes the LP's side.
@(test)
search_full_guided_root :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	loki.add_clause(&m, a, b)
	loki.add_hint(&m, a, false)
	seen: Seen
	defer delete(seen.costs)
	search := loki.Search {
		on_solution   = record,
		data          = &seen,
		max_conflicts = 1000, // backstop
		lp_root       = .Full_Guided,
		no_lns        = true,
	}
	result, cost, solution := loki.model_minimize(
		&m,
		{lits = {loki.lit_not(a)}, weights = {5}},
		context.allocator,
		&search,
	)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, cost, 0)
	if testing.expect(t, len(seen.costs) > 0) {
		testing.expect_value(t, seen.costs[0], 0)
	}
}
