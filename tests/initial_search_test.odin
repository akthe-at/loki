package tests

import loki ".."
import "core:testing"

@(private = "file")
First_Choice :: struct {
	first:                          loki.Literal,
	lp, saved:                      bool,
	decisions, incumbents, initial: int,
}

@(private = "file")
observe_choice :: proc(data: rawptr, l: loki.Literal, saved, lp: bool) {
	r := (^First_Choice)(data)
	assert(r.incumbents == 0)
	if r.decisions == 0 {r.first, r.saved, r.lp = l, saved, lp}
	r.decisions += 1
}

@(private = "file")
observe_cost :: proc(data: rawptr, costs: []int) {
	r := (^First_Choice)(data)
	if r.incumbents == 0 {r.initial = costs[0]}
	r.incumbents += 1
}

// Picking a=true immediately forces b=false. Setting b's phase to
// true is ineffective unless b is picked first or a is tried false.
@(test)
initial_alternatives :: proc(t: ^testing.T) {
	for mode in loki.Initial_Search {
		m: loki.Model
		defer loki.model_destroy(&m)
		a := loki.new_bool_var(&m)
		b := loki.new_bool_var(&m)
		loki.add_exactly_one(&m, {a, b})
		trace: First_Choice
		s := loki.Search {
			initial_search      = mode,
			on_initial_decision = observe_choice,
			on_solution         = observe_cost,
			data                = &trace,
			no_lns              = true,
		}
		result, best, bits := loki.model_maximize(&m, {lits = {b}}, search = &s)
		defer delete(bits)
		testing.expect_value(t, result, loki.Result.Sat)
		testing.expect(t, s.optimal && best == 1 && s.bound == 1 && loki.lit_is_true(b, bits))
		testing.expect(t, trace.saved && trace.decisions > 0)
		testing.expect_value(t, s.first_objective, trace.initial)
		switch mode {
		case .Default, .Polarity:
			testing.expect(t, trace.first == a && trace.initial == 0)
		case .Activity, .Coefficients, .Objective:
			testing.expect(t, trace.first == b && trace.initial == 1)
		case .Selective, .Relaxation:
			testing.expect(t, trace.lp && trace.first == loki.lit_not(a) && trace.initial == 1)
		}
	}
}

@(test)
initial_signed_terms :: proc(t: ^testing.T) {
	for hinted in ([2]bool{false, true}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		a := loki.new_bool_var(&m)
		b := loki.new_bool_var(&m)
		x := loki.new_int_var_from_values(&m, {-3, 0, 7})
		// a cancels. b has cost +8. The integer has marginal cost -2.
		g := loki.Goal {
			lits    = {a, loki.lit_not(a), loki.lit_not(b), b},
			weights = {10, 10, -5, 3},
			vars    = {x, x},
			coefs   = {1, -3},
		}
		if hinted {
			loki.add_hint(&m, b, true)
			loki.add_hint(&m, x, 0)
		}
		trace: First_Choice
		s := loki.Search {
			initial_search      = .Coefficients,
			linearization_level = 0,
			on_initial_decision = observe_choice,
			on_solution         = observe_cost,
			data                = &trace,
		}
		res, cost, bits := loki.model_minimize(&m, g, search = &s)
		defer delete(bits)
		testing.expect(t, res == .Sat && cost == -9 && s.optimal)
		testing.expect(t, trace.first == (b if hinted else loki.lit_not(b)))
		testing.expect_value(t, trace.initial, 13 if hinted else -9)
		testing.expect_value(t, s.first_objective, trace.initial)
		testing.expect(
			t,
			s.first_incumbent_work > 0 && s.first_incumbent_work <= s.deterministic_time,
		)
	}
}

@(test)
initial_limits_and_hints :: proc(t: ^testing.T) {
	for mode in loki.Initial_Search {
		m: loki.Model
		defer loki.model_destroy(&m)
		a := loki.new_bool_var(&m)
		b := loki.new_bool_var(&m)
		loki.begin_rule(&m, "required")
		loki.add_clause(&m, a)
		loki.end_rule(&m)
		loki.add_hint(&m, b, true)
		trace: First_Choice
		s := loki.Search {
			initial_search         = mode,
			presolve               = true,
			on_initial_decision    = observe_choice,
			on_solution            = observe_cost,
			data                   = &trace,
			max_deterministic_time = 1e-15,
		}
		goals := [2]loki.Goal{{lits = {b}}, {lits = {a}}}
		stopped, _, empty := loki.model_minimize_lex(&m, goals[:], search = &s)
		testing.expect(
			t,
			stopped == .Unknown && len(empty) == 0 && !s.optimal && s.proven_goals == 0,
		)
		s.max_deterministic_time = 0
		res, costs, bits := loki.model_minimize_lex(&m, goals[:], search = &s)
		defer delete(bits)
		defer delete(costs)
		testing.expect(t, res == .Sat && costs[0] == 0 && costs[1] == 1 && s.proven_goals == 2)
		testing.expect(t, trace.initial == 1 && !trace.lp && s.optimal)
		solver := loki.model_solver_make(&m)
		defer loki.solver_destroy(&solver)
		r, _ := loki.model_solver_solve(&m, &solver, {loki.lit_not(a)}, search = &s)
		testing.expect_value(t, r, loki.Result.Unsat)
	}
}

@(test)
initial_empty :: proc(t: ^testing.T) {
	for mode in loki.Initial_Search {
		m: loki.Model
		defer loki.model_destroy(&m)
		s := loki.Search {
			initial_search = mode,
		}
		result, cost, bits := loki.model_minimize(&m, {}, search = &s)
		defer delete(bits)
		testing.expect(t, result == .Sat && cost == 0 && s.optimal)
		r, values, solution := loki.model_minimize_lex(&m, nil, search = &s)
		defer delete(values)
		defer delete(solution)
		testing.expect(t, r == .Sat && len(values) == 0 && s.optimal && s.proven_goals == 0)
	}
}

// An explicit LP phase can override a hint, even for a prioritized
// variable. The decision still uses the hint's position in the order.
@(test)
priority_lp_phase :: proc(t: ^testing.T) {
	for guided in ([2]bool{false, true}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		a := loki.new_bool_var(&m)
		b := loki.new_bool_var(&m)
		loki.add_clause(&m, a, b)
		loki.add_hint(&m, b, false)
		seen: First_Choice
		s := loki.Search {
			prioritize_hints    = true,
			lp_phase            = guided,
			on_solution         = observe_cost,
			on_initial_decision = observe_choice,
			data                = &seen,
		}
		r, best, bits := loki.model_minimize(&m, {lits = {loki.lit_not(b)}}, search = &s)
		defer delete(bits)
		testing.expect(t, r == .Sat && s.optimal && best == 0)
		testing.expect_value(t, seen.first, b if guided else loki.lit_not(b))
		testing.expect(t, !seen.saved && seen.lp == guided)
		testing.expect_value(t, seen.initial, 0 if guided else 1)
	}
}
