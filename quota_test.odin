#+private
package loki

import "core:fmt"
import "core:testing"

// A completion is a five-bit mask. For an open label the rule can be
// disabled, so every compatible mask has at least one extension.
quota_oracle :: proc(pins: [5]LBool, k: int) -> (count: int, present: [5]int) {
	for mask in 0 ..< 32 {
		matches, worked := true, 0
		for pin, i in pins {
			on := (mask >> uint(i)) & 1 != 0
			if pin != .Undef && (pin == .True) != on {
				matches = false
				break
			}
			if on {worked += 1}
		}
		if !matches || worked < k {continue}
		count += 1
		for &n, i in present {n += (mask >> uint(i)) & 1}
	}
	return
}

quota_model :: proc(m: ^Model, k: int, counter: bool) -> (x: [5]Literal, label: Literal) {
	for &l in x {l = new_bool_var(m)}
	label = begin_rule(m, "quota")
	if counter {
		add_at_least(m, x[:], k)
	} else {
		add_linear(m, x[:], nil, .Ge, k)
	}
	end_rule(m)
	return
}

@(test)
quota_completions :: proc(t: ^testing.T) {
	for counter in ([2]bool{false, true}) {
		missed_bits, missed_conflicts, missed_labels := 0, 0, 0
		for k in -1 ..= 6 {
			for guard in ([3]LBool{.True, .False, .Undef}) {
				// Query each complete assignment once, then count its matches
				// across partial assignments without counting auxiliary witnesses.
				base: Model
				defer model_destroy(&base)
				x, label := quota_model(&base, k, counter)
				s := model_solver_make(&base)
				defer solver_destroy(&s)
				reduced, _ := formula_presolve(&base.formula)
				defer formula_destroy(&reduced)
				after := solver_make(&reduced)
				defer solver_destroy(&after)
				legal: [32]bool
				for &ok, mask in legal {
					p: [6]Literal
					for l, i in x {
						p[i] = l if (mask >> uint(i)) & 1 != 0 else lit_not(l)
					}
					p[5] = label if guard == .True else lit_not(label)
					n := 5 if guard == .Undef else 6
					result := solve_with_assumptions(&s, p[:n])
					testing.expect(t, result != .Unknown)
					testing.expect_value(t, solve_with_assumptions(&after, p[:n]), result)
					ok = result == .Sat
				}
				states := [3]LBool{.Undef, .False, .True}
				for code in 0 ..< 243 {
					pins: [5]LBool
					m: Model
					defer model_destroy(&m)
					bits, gate := quota_model(&m, k, counter)
					if guard != .Undef {
						add_clause(&m, gate if guard == .True else lit_not(gate))
					}
					n, fixed, values := code, 0, 0
					for &pin, i in pins {
						pin = states[n % 3]
						n /= 3
						if pin == .Undef {continue}
						fixed |= 1 << uint(i)
						if pin == .True {values |= 1 << uint(i)}
						add_clause(&m, bits[i] if pin == .True else lit_not(bits[i]))
					}
					count, present := quota_oracle(pins, k if guard == .True else 0)
					actual := 0
					for ok, mask in legal {
						if ok && mask & fixed == values {actual += 1}
					}
					testing.expectf(
						t,
						actual == count,
						"counter=%v k=%d gate=%v pins=%v got %d want %d",
						counter,
						k,
						guard,
						pins,
						actual,
						count,
					)
					root := model_solver_make(&m)
					defer solver_destroy(&root)
					conflict := root.proven_unsat || propagate(&root) != NO_REASON
					if conflict {
						testing.expect_value(t, count, 0)
						continue
					}
					if count == 0 {
						missed_conflicts += 1
						continue
					}
					if guard == .Undef {
						active, _ := quota_oracle(pins, k)
						state := lit_value(&root, gate)
						testing.expect(t, state == .Undef || (state == .False && active == 0))
						if active == 0 && state == .Undef {missed_labels += 1}
					}
					for l, i in bits {
						if pins[i] != .Undef {continue}
						switch lit_value(&root, l) {
						case .True:
							testing.expect_value(t, present[i], count)
						case .False:
							testing.expect_value(t, present[i], 0)
						case .Undef:
							if present[i] == 0 || present[i] == count {missed_bits += 1}
						}
					}
				}
			}
		}
		fmt.printfln(
			"counter=%v missed bits=%d conflicts=%d labels=%d",
			counter,
			missed_bits,
			missed_conflicts,
			missed_labels,
		)
	}
}

@(test)
quota_undo :: proc(t: ^testing.T) {
	for counter in ([2]bool{false, true}) {
		m: Model
		defer model_destroy(&m)
		x, label := quota_model(&m, 2, counter)
		s := model_solver_make(&m)
		defer solver_destroy(&s)
		new_decision_level(&s)
		assign(&s, label, NO_REASON)
		assign(&s, lit_not(x[0]), NO_REASON)
		assign(&s, lit_not(x[1]), NO_REASON)
		testing.expect_value(t, propagate(&s), NO_REASON)
		new_decision_level(&s)
		assign(&s, lit_not(x[2]), NO_REASON)
		testing.expect_value(t, propagate(&s), NO_REASON)
		for l in x[3:] {
			testing.expect_value(t, lit_value(&s, l), LBool.True)
			if !counter {
				reason := reason_lits(&s, lit_var(l))
				testing.expect_value(t, len(reason), 5)
				testing.expect_value(t, reason[0], l)
				testing.expect_value(t, reason[1], lit_not(label))
			}
		}
		backtrack(&s, 1)
		for l in x[2:] {testing.expect_value(t, lit_value(&s, l), LBool.Undef)}
		new_decision_level(&s)
		assign(&s, x[2], NO_REASON)
		assign(&s, lit_not(x[3]), NO_REASON)
		testing.expect_value(t, propagate(&s), NO_REASON)
		testing.expect_value(t, lit_value(&s, x[4]), LBool.True)
		// Negating D with A,B,C absent contradicts the active quota only.
		absent := [5]Literal{lit_not(x[0]), lit_not(x[1]), lit_not(x[2]), lit_not(x[3]), label}
		testing.expect_value(t, solve_with_assumptions(&s, absent[:]), Result.Unsat)
		absent[4] = lit_not(label)
		testing.expect_value(t, solve_with_assumptions(&s, absent[:]), Result.Sat)
	}
}
