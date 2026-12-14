package tests

import loki ".."
import "core:testing"

AUTOMATON_OFF :: 0
AUTOMATON_DAY :: 1
AUTOMATON_NIGHT :: 2

AUTOMATON_READY :: 0
AUTOMATON_AFTER_NIGHT :: 1

automaton_shift_transitions :: proc() -> [5]loki.Automaton_Transition {
	return {
		{AUTOMATON_READY, AUTOMATON_OFF, AUTOMATON_READY},
		{AUTOMATON_READY, AUTOMATON_DAY, AUTOMATON_READY},
		{AUTOMATON_READY, AUTOMATON_NIGHT, AUTOMATON_AFTER_NIGHT},
		{AUTOMATON_AFTER_NIGHT, AUTOMATON_OFF, AUTOMATON_READY},
		{AUTOMATON_AFTER_NIGHT, AUTOMATON_NIGHT, AUTOMATON_AFTER_NIGHT},
	}
}

// This checker reads adjacent shifts directly. It has no state or transition table.
automaton_adjacent_shifts_ok :: proc(shifts: []int) -> bool {
	for i in 1 ..< len(shifts) {
		if shifts[i - 1] == AUTOMATON_NIGHT && shifts[i] == AUTOMATON_DAY {
			return false
		}
	}
	return true
}

automaton_pin_shifts :: proc(m: ^loki.Model, shifts: [4]int) -> [4]loki.Int_Var {
	vars: [4]loki.Int_Var
	for value, i in shifts {
		vars[i] = loki.new_int_var(m, AUTOMATON_OFF, AUTOMATON_NIGHT)
		loki.add_clause(m, loki.int_eq(m, vars[i], value))
	}
	return vars
}

automaton_expect_result :: proc(t: ^testing.T, m: ^loki.Model, want: loki.Result) {
	result, solution := loki.model_solve(m)
	defer delete(solution)
	testing.expect_value(t, result, want)
}

@(test)
automaton_checks_all_four_day_sequences :: proc(t: ^testing.T) {
	transitions := automaton_shift_transitions()
	checked, accepted, rejected := 0, 0, 0
	for a in AUTOMATON_OFF ..= AUTOMATON_NIGHT {
		for b in AUTOMATON_OFF ..= AUTOMATON_NIGHT {
			for c in AUTOMATON_OFF ..= AUTOMATON_NIGHT {
				for d in AUTOMATON_OFF ..= AUTOMATON_NIGHT {
					m: loki.Model
					defer loki.model_destroy(&m)
					shifts := [4]int{a, b, c, d}
					vars := automaton_pin_shifts(&m, shifts)
					loki.add_automaton(
						&m, vars[:], 2, AUTOMATON_READY,
						{AUTOMATON_READY, AUTOMATON_AFTER_NIGHT}, transitions[:],
					)
					result, solution := loki.model_solve(&m)
					defer delete(solution)
					want := loki.Result.Unsat
					if automaton_adjacent_shifts_ok(shifts[:]) {
						want = .Sat
					}
					testing.expectf(t, result == want, "%v: got %v, want %v", shifts, result, want)
					checked += 1
					accepted += 1 if result == .Sat else 0
					rejected += 1 if result == .Unsat else 0
				}
			}
		}
	}
	testing.expect_value(t, checked, 81)
	testing.expect_value(t, accepted, 55)
	testing.expect_value(t, rejected, 26)
}

@(test)
automaton_rejects_nonaccepting_final_state :: proc(t: ^testing.T) {
	transitions := automaton_shift_transitions()
	shifts := [4]int{AUTOMATON_DAY, AUTOMATON_OFF, AUTOMATON_OFF, AUTOMATON_NIGHT}
	testing.expect(t, automaton_adjacent_shifts_ok(shifts[:]))
	for accept_night in ([2]bool{true, false}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		vars := automaton_pin_shifts(&m, shifts)
		finals := [2]int{AUTOMATON_READY, AUTOMATON_AFTER_NIGHT}
		if accept_night {
			loki.add_automaton(&m, vars[:], 2, AUTOMATON_READY, finals[:], transitions[:])
			automaton_expect_result(t, &m, .Sat)
		} else {
			loki.add_automaton(&m, vars[:], 2, AUTOMATON_READY, finals[:1], transitions[:])
			automaton_expect_result(t, &m, .Unsat)
		}
	}
}

@(test)
automaton_reports_its_rule :: proc(t: ^testing.T) {
	transitions := automaton_shift_transitions()
	m: loki.Model
	defer loki.model_destroy(&m)
	vars := automaton_pin_shifts(&m, {AUTOMATON_NIGHT, AUTOMATON_DAY, AUTOMATON_OFF, AUTOMATON_OFF})
	label := loki.begin_rule(&m, "rest after nights")
	loki.add_automaton(
		&m, vars[:], 2, AUTOMATON_READY,
		{AUTOMATON_READY, AUTOMATON_AFTER_NIGHT}, transitions[:],
	)
	loki.end_rule(&m)

	result, solution, broken := loki.model_explain(&m)
	defer delete(solution)
	defer delete(broken)
	testing.expect_value(t, result, loki.Result.Unsat)
	testing.expect_value(t, len(broken), 1)
	if len(broken) == 1 {
		testing.expect_value(t, broken[0], "rest after nights")
	}

	s := loki.model_solver_make(&m)
	defer loki.solver_destroy(&s)
	disabled := loki.solve_with_assumptions(&s, {loki.lit_not(label)})
	testing.expect_value(t, disabled, loki.Result.Sat)
}

@(test)
automaton_handles_empty_input_and_missing_choices :: proc(t: ^testing.T) {
	for empty in ([2]bool{true, false}) {
		for accepts_start in ([2]bool{true, false}) {
			m: loki.Model
			defer loki.model_destroy(&m)
			vars: []loki.Int_Var
			x := [1]loki.Int_Var{loki.new_int_var(&m, 0, 0)}
			if !empty {
				vars = x[:]
			}
			finals := [1]int{0}
			n := 1 if accepts_start else 0
			loki.add_automaton(&m, vars, 1, 0, finals[:n], {})
			want := loki.Result.Sat if empty && accepts_start else loki.Result.Unsat
			automaton_expect_result(t, &m, want)
		}
	}
}

@(test)
automaton_respects_domain_holes_and_repeated_handles :: proc(t: ^testing.T) {
	for value in ([2]int{-2, 4}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		x := loki.new_int_var_from_values(&m, {-2, 4})
		transitions := [3]loki.Automaton_Transition{{0, -2, 0}, {0, -2, 1}, {0, 0, 1}}
		loki.add_automaton(&m, {x, x}, 2, 0, {1, 1}, transitions[:])
		loki.add_clause(&m, loki.int_eq(&m, x, value))
		want := loki.Result.Sat if value == -2 else loki.Result.Unsat
		automaton_expect_result(t, &m, want)
	}

	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var_from_values(&m, {-2, 4})
	loki.add_automaton(&m, {x}, 2, 0, {1}, {{0, 0, 1}})
	automaton_expect_result(t, &m, .Unsat)
}

@(test)
automaton_uses_requested_start :: proc(t: ^testing.T) {
	transitions := automaton_shift_transitions()
	for start in ([2]int{AUTOMATON_READY, AUTOMATON_AFTER_NIGHT}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		x := loki.new_int_var(&m, AUTOMATON_DAY, AUTOMATON_DAY)
		loki.add_automaton(
			&m, {x}, 2, start,
			{AUTOMATON_READY, AUTOMATON_AFTER_NIGHT}, transitions[:],
		)
		want := loki.Result.Sat if start == AUTOMATON_READY else loki.Result.Unsat
		automaton_expect_result(t, &m, want)
	}
}
