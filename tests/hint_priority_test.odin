package tests

import loki ".."
import "base:intrinsics"
import "core:slice"
import "core:testing"

@(test)
priority_order_and_phases :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	c := loki.new_bool_var(&m)
	root := loki.new_bool_var(&m)
	loki.add_clause(&m, root)
	loki.add_exactly_one(&m, {a, b})
	loki.add_hint(&m, root, false)
	loki.add_hint(&m, c, true)
	loki.add_hint(&m, loki.lit_not(b), false)
	loki.add_hint(&m, loki.lit_not(c), true)

	// Positive phases alone let a preempt b. The first occurrence of c
	// wins its position, the last wins its phase.
	for enabled in ([2]bool{false, true}) {
		s := loki.model_solver_make(&m)
		defer loki.solver_destroy(&s)
		search := loki.Search {
			prioritize_hints = enabled,
		}
		r, bits := loki.model_solver_solve(&m, &s, nil, search = &search)
		defer delete(bits)
		if !testing.expect_value(t, r, loki.Result.Sat) {return}
		testing.expect(t, loki.lit_is_true(root, bits) && !loki.lit_is_true(c, bits))
		testing.expect_value(t, loki.lit_is_true(b, bits), enabled)
		testing.expect_value(t, s.trail[1], loki.lit_not(c) if enabled else a)
		testing.expect_value(t, s.decisions, 2)
	}
}

@(test)
priority_rules_and_reuse :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	c := loki.new_bool_var(&m)
	label := loki.begin_rule(&m, "required")
	loki.add_clause(&m, a)
	loki.end_rule(&m)
	loki.add_exactly_one(&m, {b, c})
	loki.add_hint(&m, label, false)
	loki.add_hint(&m, c, true)
	s := loki.model_solver_make(&m)
	defer loki.solver_destroy(&s)
	search := loki.Search {
		prioritize_hints = true,
	}
	r, _ := loki.model_solver_solve(&m, &s, {b, loki.lit_not(a)}, search = &search)
	testing.expect_value(t, r, loki.Result.Unsat)
	testing.expect_value(t, len(s.failed_assumptions), 2)
	testing.expect(t, slice.contains(s.failed_assumptions[:], label))
	testing.expect(t, slice.contains(s.failed_assumptions[:], loki.lit_not(a)))
	name, ok := loki.model_rule_name(&m, label)
	testing.expect(t, ok && name == "required")
	r1, forced := loki.model_solver_solve(&m, &s, {b}, search = &search)
	defer delete(forced)
	testing.expect(t, r1 == .Sat && !loki.lit_is_true(c, forced))
	testing.expect_value(t, len(s.failed_assumptions), 0)

	// Reuse the variable order, but keep the saved false phase from b.
	r2, saved := loki.model_solver_solve(&m, &s, nil, search = &search)
	defer delete(saved)
	testing.expect(t, r2 == .Sat && !loki.lit_is_true(c, saved))
	testing.expect_value(t, s.trail[s.level_starts[1]], loki.lit_not(c))
	loki.solver_set_phase(&s, c)
	r3, again := loki.model_solver_solve(&m, &s, nil, search = &search)
	defer delete(again)
	testing.expect(t, r3 == .Sat && loki.lit_is_true(c, again))
}

@(test)
priority_yields_after_conflict :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	bad := loki.new_bool_var(&m)
	x := loki.new_bool_var(&m)
	loki.add_clause(&m, loki.lit_not(bad), x)
	loki.add_clause(&m, loki.lit_not(bad), loki.lit_not(x))
	loki.add_exactly_one(&m, {a, b})
	loki.add_hint(&m, bad, true)
	loki.add_hint(&m, b, true)
	s := loki.model_solver_make(&m)
	defer loki.solver_destroy(&s)
	s.restart_unit = 1
	search := loki.Search {
		prioritize_hints = true,
	}
	r, bits := loki.model_solver_solve(&m, &s, nil, search = &search)
	defer delete(bits)
	testing.expect(t, r == .Sat && loki.lit_is_true(a, bits))
	testing.expect(t, s.conflicts == 1 && s.restarts == 1)
	// The learned unit survives. The remaining hint gets a new turn.
	loki.solver_set_phase(&s, b)
	r2, second := loki.model_solver_solve(&m, &s, nil, search = &search)
	defer delete(second)
	testing.expect(t, r2 == .Sat && loki.lit_is_true(b, second))
	testing.expect(t, search.conflicts == 0 && !loki.lit_is_true(bad, second))
}

@(test)
priority_scan_limits :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_bool_var(&m)
	loki.add_clause(&m, x)
	for _ in 0 ..< 20_000 {loki.add_hint(&m, x, false)}
	stop := true
	limits := [3]loki.Search{{stop = &stop}, {time_limit = 1}, {max_deterministic_time = 1e-5}}
	for &search in limits {
		search.prioritize_hints = true
		r, bits := loki.model_solve(&m, search = &search)
		defer delete(bits)
		testing.expect(t, r == .Unknown && len(bits) == 0)
		if search.max_deterministic_time > 0 {
			testing.expect(
				t,
				search.deterministic_time >= 1e-5 && search.deterministic_time < 2e-5,
			)
		}
	}
}

@(test)
priority_integer_channels :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var_from_values(&m, {1, 5, 9})
	ge := loki.int_ge(&m, x, 9)
	eq := loki.int_eq(&m, x, 5)
	loki.add_hint(&m, ge, true)
	loki.add_hint(&m, eq, false)
	loki.add_hint(&m, x, 1)
	loki.add_hint(&m, x, 5)
	search := loki.Search {
		prioritize_hints = true,
	}
	r, bits := loki.model_solve(&m, search = &search)
	defer delete(bits)
	if !testing.expect_value(t, r, loki.Result.Sat) {return}
	testing.expect(t, !loki.lit_is_true(ge, bits) && loki.lit_is_true(eq, bits))
	testing.expect_value(t, loki.int_value(&m, x, bits), 5)
}

@(test)
priority_ranked_stop :: proc(t: ^testing.T) {
	for stop_early in ([2]bool{false, true}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		a := loki.new_bool_var(&m)
		b := loki.new_bool_var(&m)
		loki.add_exactly_one(&m, {a, b})
		loki.add_hint(&m, b, true)
		stop := false
		search := loki.Search {
			prioritize_hints    = true,
			presolve            = true,
			linearization_level = 0,
			stop                = &stop,
			data                = &stop,
		}
		if stop_early {
			search.on_solution = proc(data: rawptr, costs: []int) {
				intrinsics.atomic_store((^bool)(data), true)
			}
		}
		goals := [2]loki.Goal{{}, {lits = {b}}}
		r, costs, bits := loki.model_minimize_lex(&m, goals[:], search = &search)
		defer delete(bits)
		defer delete(costs)
		if !testing.expect_value(t, r, loki.Result.Sat) {return}
		testing.expect_value(t, search.proven_goals, 1 if stop_early else 2)
		testing.expect_value(t, search.optimal, !stop_early)
		testing.expect_value(t, loki.lit_is_true(b, bits), stop_early)
		testing.expect_value(t, costs[1], 1 if stop_early else 0)
		bound, ok := search.final_bound.?
		testing.expect(t, ok && bound == 0)
	}
}

// Each mask defines the complete set of allowed assignments of three
// Booleans. Forbid the others with clauses and check both search paths.
@(test)
priority_enumerated :: proc(t: ^testing.T) {
	for mask in 0 ..< 256 {
		m: loki.Model
		defer loki.model_destroy(&m)
		x: [3]loki.Literal
		for &l in x {l = loki.new_bool_var(&m)}
		best := 8
		for value in 0 ..< 8 {
			if mask & (1 << uint(value)) != 0 {
				best = min(best, value)
				continue
			}
			clause: [3]loki.Literal
			for l, i in x {
				clause[i] = l if value & (1 << uint(i)) == 0 else loki.lit_not(l)
			}
			loki.add_clause(&m, ..clause[:])
		}
		loki.add_hint(&m, x[2], true)
		loki.add_hint(&m, x[1], mask % 2 == 0)
		if mask % 3 == 0 {loki.add_hint(&m, x[0], false)}
		search := loki.Search {
			prioritize_hints = true,
			presolve         = mask % 2 == 0,
		}
		r, bits := loki.model_solve(&m, search = &search)
		defer delete(bits)
		status := loki.Result.Unsat if mask == 0 else loki.Result.Sat
		testing.expect_value(t, r, status)
		if r == .Sat {testing.expect(t, loki.formula_satisfied(m.formula, bits))}
		opt, cost, solution := loki.model_minimize(
			&m,
			{lits = x[:], weights = {1, 2, 4}},
			search = &search,
		)
		defer delete(solution)
		testing.expect_value(t, opt, status)
		if opt == .Sat {
			testing.expect(t, search.optimal && cost == best && search.bound == best)
			testing.expect(t, loki.formula_satisfied(m.formula, solution))
			for l, i in x {testing.expect_value(t, loki.lit_is_true(l, solution), best & (1 << uint(i)) != 0)}
		}
	}
}

// Hints that already match the heap order should cost exactly one scan,
// even if optimization runs several rounds on a later objective.
@(test)
priority_only_initial :: proc(t: ^testing.T) {
	baseline: loki.Search
	for trial in 0 ..< 4 {
		m: loki.Model
		defer loki.model_destroy(&m)
		x := independent_set(&m, 300, 900)
		defer delete(x)
		weights: [300]int
		for &w in weights {w = -1}
		goals := [2]loki.Goal{{}, {lits = x, weights = weights[:]}}
		if trial >= 2 {for _ in 0 ..< 100 {loki.add_hint(&m, x[0], true)}}
		extra := 101 * loki.SEARCH_WORK_SECONDS if trial == 3 else 0.0
		search := loki.Search {
			prioritize_hints       = trial % 2 == 1,
			max_deterministic_time = 0.12 + extra,
			linearization_level    = 0,
		}
		r, costs, bits := loki.model_minimize_lex(&m, goals[:], search = &search)
		defer delete(costs)
		defer delete(bits)
		testing.expect(t, r == .Sat && !search.optimal && search.proven_goals == 1)
		testing.expect(t, search.lns_tries > 0 && loki.formula_satisfied(m.formula, bits))
		if trial == 0 {baseline = search}
		testing.expect_value(t, search.decisions, baseline.decisions)
		testing.expect_value(t, search.conflicts, baseline.conflicts)
		testing.expect_value(t, search.lns_tries, baseline.lns_tries)
		testing.expect_value(t, search.solutions, baseline.solutions)
		testing.expect(
			t,
			abs(search.first_incumbent_work - baseline.first_incumbent_work - extra) < 1e-12,
		)
		testing.expect(
			t,
			abs(search.deterministic_time - baseline.deterministic_time - extra) < 1e-12,
		)
	}
}
