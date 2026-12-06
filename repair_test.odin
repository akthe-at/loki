#+private
package loki

import "core:testing"

@(test)
repair_releases_blocking_schedule_literals :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	shift := new_bool_var(&m)
	add_clause(&m, lit_not(b), shift)
	add_hint(&m, a, true)
	add_hint(&m, b, false)
	add_hint(&m, shift, false)
	g := Goal {
		lits    = {a, b},
		weights = {-1, -1},
	}
	s := Search {
		linearization_level = 0,
		no_lns              = true,
		repair_budget       = 1,
	}
	r, cost, solution := model_minimize(&m, g, search = &s)
	defer delete(solution)
	testing.expect_value(t, r, Result.Sat)
	testing.expect(t, s.optimal && s.repair_report.improved)
	testing.expect_value(t, s.repair_report.cores, 1)
	testing.expect_value(t, s.repair_report.released, 1)
	testing.expect_value(t, cost, -2)
	testing.expect_value(t, s.bound, -2)
	testing.expect(t, formula_satisfied(m.formula, solution))
	testing.expect(t, lit_is_true(shift, solution))
}

@(test)
repair_respects_the_policy_at_the_trivial_bound :: proc(t: ^testing.T) {
	tiny :: 1e-12
	cases := [?]struct {
		tightened, require_tightened: bool,
		budget, trivial_cap:          f64,
		want_repair:                  bool,
	} {
		{false, true, 1, 0, false},
		{true, true, 1, 0, true},
		{false, false, 1, tiny, false},
		{true, false, 1, tiny, true},
		{false, false, tiny, 1, false},
	}
	for c in cases {
		m: Model
		defer model_destroy(&m)
		a := new_bool_var(&m)
		b := new_bool_var(&m)
		shift := new_bool_var(&m)
		add_clause(&m, lit_not(b), shift)
		add_hint(&m, a, true)
		add_hint(&m, b, false)
		add_hint(&m, shift, false)

		lits := [3]Literal{a, b, 0}
		weights := [3]int{-1, -1, -1}
		n := 2
		if c.tightened {
			excluded := new_bool_var(&m)
			add_clause(&m, lit_not(excluded))
			lits[2] = excluded
			n = 3
		}
		g := Goal {
			lits    = lits[:n],
			weights = weights[:n],
		}
		s := Search {
			linearization_level            = 0,
			no_lns                         = true,
			repair_budget                  = c.budget,
			repair_require_tightened_bound = c.require_tightened,
			repair_trivial_bound_budget    = c.trivial_cap,
		}
		r, cost, solution := model_minimize(&m, g, search = &s)
		defer delete(solution)
		testing.expect_value(t, r, Result.Sat)
		testing.expect(t, s.optimal && formula_satisfied(m.formula, solution))
		testing.expect_value(t, cost, -2)
		testing.expect_value(t, s.bound, -2)
		testing.expect_value(t, s.repair_report.improved, c.want_repair)
		testing.expect_value(t, s.repair_report.tries > 0, c.want_repair)
	}
}

@(test)
repair_keeps_the_original_incumbent_when_target_is_infeasible :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	add_clause(&m, lit_not(a), lit_not(b))
	g := Goal {
		lits    = {a, b},
		weights = {-1, -1},
	}
	gb := goal_bound_make(&m, g)
	snap := snapshot_make(&m)
	defer snapshot_destroy(&snap)
	snap.bools[0] = true
	snap.ints[gb.slack] = 1
	lines_before := len(m.formula.linears)
	success, _ := repair_at_bound(&m, g, gb, -2, &snap, 1, {}, nil)
	testing.expect(t, !success)
	testing.expect(t, snap.bools[0] && !snap.bools[1])
	testing.expect_value(t, snap.ints[gb.slack], 1)
	testing.expect_value(t, len(m.formula.linears), lines_before)
}

@(test)
repair_is_charged_to_the_main_search :: proc(t: ^testing.T) {
	s: Solver
	search := Search {
		max_deterministic_time = 0.25,
	}
	search.repair_report.work = 0.25
	testing.expect_value(t, search_work_used(&s, &search), 0.25)
	testing.expect(t, search_used_up(&s, &search, {}))
	testing.expect_value(t, search_round(&s, &search, {}, nil, 1), Result.Unknown)
	testing.expect_value(t, s.search_work, 0)
}
