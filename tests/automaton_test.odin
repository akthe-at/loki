package tests

import loki ".."
import "core:fmt"
import "core:testing"
import "core:time"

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
						&m,
						vars[:],
						2,
						AUTOMATON_READY,
						{AUTOMATON_READY, AUTOMATON_AFTER_NIGHT},
						transitions[:],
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
	vars := automaton_pin_shifts(
		&m,
		{AUTOMATON_NIGHT, AUTOMATON_DAY, AUTOMATON_OFF, AUTOMATON_OFF},
	)
	label := loki.begin_rule(&m, "rest after nights")
	loki.add_automaton(
		&m,
		vars[:],
		2,
		AUTOMATON_READY,
		{AUTOMATON_READY, AUTOMATON_AFTER_NIGHT},
		transitions[:],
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
			&m,
			{x},
			2,
			start,
			{AUTOMATON_READY, AUTOMATON_AFTER_NIGHT},
			transitions[:],
		)
		want := loki.Result.Sat if start == AUTOMATON_READY else loki.Result.Unsat
		automaton_expect_result(t, &m, want)
	}
}

// A person can work at most one shift per day. Both bits false means off.
automaton_link_shift :: proc(m: ^loki.Model, shift: loki.Int_Var, day, night: loki.Literal) {
	for bit, i in ([2]loki.Literal{day, night}) {
		match_shift := loki.int_eq(m, shift, i + 1)
		loki.add_clause(m, loki.lit_not(bit), match_shift)
		loki.add_clause(m, loki.lit_not(match_shift), bit)
	}
}

@(test)
automaton_channels_one_day :: proc(t: ^testing.T) {
	// Columns are (day, night) in the same order as patterns.
	patterns := [4][2]bool{{false, false}, {true, false}, {false, true}, {true, true}}
	expected := [3][4]loki.Result {
		AUTOMATON_OFF   = {.Sat, .Unsat, .Unsat, .Unsat},
		AUTOMATON_DAY   = {.Unsat, .Sat, .Unsat, .Unsat},
		AUTOMATON_NIGHT = {.Unsat, .Unsat, .Sat, .Unsat},
	}

	checked, accepted, rejected := 0, 0, 0
	for row, symbol in expected {
		for bits, column in patterns {
			m: loki.Model
			defer loki.model_destroy(&m)
			shift := loki.new_int_var(&m, AUTOMATON_OFF, AUTOMATON_NIGHT)
			day := loki.new_bool_var(&m)
			night := loki.new_bool_var(&m)
			automaton_link_shift(&m, shift, day, night)

			loki.add_clause(&m, loki.int_eq(&m, shift, symbol))
			loki.add_clause(&m, day if bits[0] else loki.lit_not(day))
			loki.add_clause(&m, night if bits[1] else loki.lit_not(night))

			result, solution := loki.model_solve(&m)
			defer delete(solution)
			want := row[column]
			testing.expectf(
				t,
				result == want,
				"shift=%v day=%v night=%v got %v, want %v",
				symbol,
				bits[0],
				bits[1],
				result,
				want,
			)
			checked += 1
			accepted += 1 if result == .Sat else 0
			rejected += 1 if result == .Unsat else 0
		}
	}
	testing.expect_value(t, checked, 12)
	testing.expect_value(t, accepted, 3)
	testing.expect_value(t, rejected, 9)
}

automaton_roster :: proc(index: int) -> (shifts: [4]int) {
	n := index
	for &shift in shifts {
		shift = n % 3
		n /= 3
	}
	return
}

// Both paths receive only work-bit pins. The automaton must infer its symbols.
automaton_roster_result :: proc(
	t: ^testing.T,
	shifts: [4]int,
	start: int,
	ready_only, use_path: bool,
) -> loki.Result {
	before := time.tick_now()
	m: loki.Model
	defer loki.model_destroy(&m)
	days, nights: [4]loki.Literal
	vars: [4]loki.Int_Var
	for shift, i in shifts {
		days[i] = loki.new_bool_var(&m)
		nights[i] = loki.new_bool_var(&m)
		loki.add_clause(&m, days[i] if shift == AUTOMATON_DAY else loki.lit_not(days[i]))
		loki.add_clause(&m, nights[i] if shift == AUTOMATON_NIGHT else loki.lit_not(nights[i]))
		if use_path {
			vars[i] = loki.new_int_var(&m, AUTOMATON_OFF, AUTOMATON_NIGHT)
			automaton_link_shift(&m, vars[i], days[i], nights[i])
		} else {
			loki.add_clause(&m, loki.lit_not(days[i]), loki.lit_not(nights[i]))
		}
	}
	if use_path {
		edges := automaton_shift_transitions()
		finals := [2]int{AUTOMATON_READY, AUTOMATON_AFTER_NIGHT}
		count := 1 if ready_only else 2
		loki.add_automaton(&m, vars[:], 2, start, finals[:count], edges[:])
	} else {
		if start == AUTOMATON_AFTER_NIGHT {
			loki.add_clause(&m, loki.lit_not(days[0]))
		}
		for i in 1 ..< len(days) {
			loki.add_clause(&m, loki.lit_not(nights[i - 1]), loki.lit_not(days[i]))
		}
		if ready_only {
			loki.add_clause(&m, loki.lit_not(nights[3]))
		}
	}
	built := time.tick_now()
	result, solution := loki.model_solve(&m)
	defer delete(solution)
	solved := time.tick_now()
	if result == .Sat {
		for shift, i in shifts {
			testing.expect_value(t, loki.lit_is_true(days[i], solution), shift == AUTOMATON_DAY)
			testing.expect_value(
				t,
				loki.lit_is_true(nights[i], solution),
				shift == AUTOMATON_NIGHT,
			)
		}
	}
	when #config(LOKI_ROSTER_TIMING, false) {
		fmt.printfln(
			"trial,%d%d%d%d,%d,%t,%t,%d,%d,%d,%d,%v",
			shifts[0],
			shifts[1],
			shifts[2],
			shifts[3],
			start,
			ready_only,
			use_path,
			m.formula.num_vars,
			len(m.formula.clauses),
			i64(time.tick_diff(before, built)),
			i64(time.tick_diff(built, solved)),
			result,
		)
	}
	return result
}

@(test)
automaton_matches_roster_clauses :: proc(t: ^testing.T) {
	for start in ([2]int{AUTOMATON_READY, AUTOMATON_AFTER_NIGHT}) {
		for ready_only in ([2]bool{false, true}) {
			for index in 0 ..< 81 {
				shifts := automaton_roster(index)
				ok :=
					automaton_adjacent_shifts_ok(shifts[:]) &&
					(start == AUTOMATON_READY || shifts[0] != AUTOMATON_DAY) &&
					(!ready_only || shifts[3] != AUTOMATON_NIGHT)
				want := loki.Result.Sat if ok else loki.Result.Unsat
				for arm in 0 ..< 2 {
					path := (index + arm) % 2 == 1
					got := automaton_roster_result(t, shifts, start, ready_only, path)
					testing.expectf(
						t,
						got == want,
						"%v start=%v ready_only=%v path=%v got %v want %v",
						shifts,
						start,
						ready_only,
						path,
						got,
						want,
					)
				}
			}
		}
	}
}

@(test)
automaton_limits_consecutive_nights :: proc(t: ^testing.T) {
	// State counts trailing nights. Off and day reset the count.
	edges := [8]loki.Automaton_Transition {
		{0, AUTOMATON_OFF, 0},
		{0, AUTOMATON_DAY, 0},
		{0, AUTOMATON_NIGHT, 1},
		{1, AUTOMATON_OFF, 0},
		{1, AUTOMATON_DAY, 0},
		{1, AUTOMATON_NIGHT, 2},
		{2, AUTOMATON_OFF, 0},
		{2, AUTOMATON_DAY, 0},
	}
	for carry in 0 ..= 2 {
		accepted := 0
		for index in 0 ..< 81 {
			shifts := automaton_roster(index)
			run := carry
			want := loki.Result.Sat
			for shift in shifts {
				run = run + 1 if shift == AUTOMATON_NIGHT else 0
				if run >= 3 {
					want = .Unsat
					break
				}
			}
			m: loki.Model
			defer loki.model_destroy(&m)
			vars := automaton_pin_shifts(&m, shifts)
			loki.add_automaton(&m, vars[:], 3, carry, {0, 1, 2}, edges[:])
			got, solution := loki.model_solve(&m)
			defer delete(solution)
			testing.expectf(t, got == want, "%v carry=%v got %v want %v", shifts, carry, got, want)
			accepted += 1 if got == .Sat else 0
		}
		if carry == 0 {
			testing.expect_value(t, accepted, 76)
		}
	}
}
