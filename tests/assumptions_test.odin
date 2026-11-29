package tests

import loki ".."
import "core:fmt"
import "core:slice"
import "core:strings"
import "core:testing"

// D turns DIMACS literals into Literals, to keep the tests readable.
@(private = "file")
D :: proc(xs: ..int, allocator := context.temp_allocator) -> []Literal {
	out := make([]Literal, len(xs), allocator)
	for x, i in xs {
		out[i] = loki.lit_from_dimacs(x)
	}
	return out
}

@(private = "file")
Literal :: loki.Literal

// same_set reports whether a and b hold the same literals, in any order.
@(private = "file")
same_set :: proc(a, b: []Literal) -> bool {
	if len(a) != len(b) {
		return false
	}
	for l in a {
		if !slice.contains(b, l) {
			return false
		}
	}
	return true
}

// (¬x1 ∨ ¬x2) with assumptions x3, x1, x4, x2: x1 makes x2 false, so x1 and
// x2 clash, and x3 and x4 have nothing to do with it.
@(test)
assumptions_report_only_the_clash :: proc(t: ^testing.T) {
	f, s := make_solver(t, "p cnf 4 1\n-1 -2 0\n")
	defer destroy(f, &s)

	testing.expect_value(t, loki.solve_with_assumptions(&s, D(3, 1, 4, 2)), loki.Result.Unsat)
	testing.expectf(
		t,
		same_set(s.failed_assumptions[:], D(1, 2)),
		"failed %v, want x1 and x2",
		s.failed_assumptions,
	)

	// the assumptions were for that call only
	testing.expect_value(t, loki.solve(&s), loki.Result.Sat)
	testing.expect_value(t, len(s.failed_assumptions), 0)

	// and they really are made true
	testing.expect_value(t, loki.solve_with_assumptions(&s, D(1, 4)), loki.Result.Sat)
	testing.expect_value(t, s.values[0], loki.LBool.True)
	testing.expect_value(t, s.values[1], loki.LBool.False)
	testing.expect_value(t, s.values[3], loki.LBool.True)
}

// An assumption the formula makes false at level 0 fails on its own.
@(test)
assumption_false_at_root :: proc(t: ^testing.T) {
	f, s := make_solver(t, "p cnf 2 1\n-1 0\n")
	defer destroy(f, &s)

	testing.expect_value(t, loki.solve_with_assumptions(&s, D(2, 1)), loki.Result.Unsat)
	testing.expectf(
		t,
		same_set(s.failed_assumptions[:], D(1)),
		"failed %v, want x1",
		s.failed_assumptions,
	)
	testing.expect_value(t, loki.solve(&s), loki.Result.Sat)
}

// x1 and ¬x1 as assumptions: both are in the clash.
@(test)
contradictory_assumptions :: proc(t: ^testing.T) {
	f, s := make_solver(t, "p cnf 2 0\n")
	defer destroy(f, &s)

	testing.expect_value(t, loki.solve_with_assumptions(&s, D(2, 1, -1)), loki.Result.Unsat)
	testing.expectf(
		t,
		same_set(s.failed_assumptions[:], D(1, -1)),
		"failed %v, want x1 and ¬x1",
		s.failed_assumptions,
	)
}

// A formula that is Unsat by itself blames no assumption.
@(test)
unsat_formula_blames_no_assumption :: proc(t: ^testing.T) {
	text := pigeonhole_dimacs(3, 2)
	defer delete(text)
	f, s := make_solver(t, text)
	defer destroy(f, &s)

	testing.expect_value(t, loki.solve_with_assumptions(&s, D(1)), loki.Result.Unsat)
	testing.expect_value(t, len(s.failed_assumptions), 0)
	testing.expect_value(t, loki.solve_with_assumptions(&s, D(2)), loki.Result.Unsat)
	testing.expect_value(t, len(s.failed_assumptions), 0)
}

// Random small formulas, each solved four times on the same solver under
// different assumptions, checked against brute force. On Unsat, the failed
// assumptions must be a subset of the assumptions that is Unsat by itself.
@(test)
assumptions_match_brute_force :: proc(t: ^testing.T) {
	NUM_VARS :: 7
	rng := u64(0x9E3779B97F4A7C15)
	next :: proc(state: ^u64, n: int) -> int {
		state^ ~= state^ << 13
		state^ ~= state^ >> 7
		state^ ~= state^ << 17
		return int(state^ % u64(n))
	}
	random_lit :: proc(state: ^u64) -> int {
		v := next(state, NUM_VARS) + 1
		return v if next(state, 2) == 0 else -v
	}

	for case_i in 0 ..< 300 {
		b := strings.builder_make()
		defer strings.builder_destroy(&b)
		clauses := make([dynamic][]int)
		defer {
			for c in clauses {
				delete(c)
			}
			delete(clauses)
		}
		for _ in 0 ..< 3 + next(&rng, 16) {
			c := make([]int, 1 + next(&rng, 3))
			for &x in c {
				x = random_lit(&rng)
			}
			append(&clauses, c)
		}
		fmt.sbprintf(&b, "p cnf %d %d\n", NUM_VARS, len(clauses))
		for c in clauses {
			for x in c {
				fmt.sbprintf(&b, "%d ", x)
			}
			strings.write_string(&b, "0\n")
		}
		f, s := make_solver(t, strings.to_string(b))
		defer destroy(f, &s)

		for _ in 0 ..< 4 {
			assumed := make([]int, 1 + next(&rng, 4))
			defer delete(assumed)
			for &x in assumed {
				x = random_lit(&rng)
			}

			got := loki.solve_with_assumptions(&s, D(..assumed))
			want :=
				loki.Result.Sat if brute_force_sat(clauses[:], assumed, NUM_VARS) else loki.Result.Unsat
			if !testing.expectf(
				t,
				got == want,
				"case %d, assuming %v: got %v, want %v",
				case_i,
				assumed,
				got,
				want,
			) {
				continue
			}

			if got == .Sat {
				// the model satisfies the formula and every assumption
				for c in clauses {
					ok := false
					for x in c {
						ok ||= lit_holds(&s, x)
					}
					testing.expectf(t, ok, "case %d: Sat model breaks clause %v", case_i, c)
				}
				for x in assumed {
					testing.expectf(
						t,
						lit_holds(&s, x),
						"case %d: Sat model breaks assumption %d",
						case_i,
						x,
					)
				}
				continue
			}

			// Unsat: failed ⊆ assumed, and failed alone is already Unsat
			failed := make([]int, len(s.failed_assumptions))
			defer delete(failed)
			for l, i in s.failed_assumptions {
				failed[i] = to_dimacs(l)
				testing.expectf(
					t,
					slice.contains(assumed, failed[i]),
					"case %d: failed %d was not assumed",
					case_i,
					failed[i],
				)
			}
			testing.expectf(
				t,
				!brute_force_sat(clauses[:], failed, NUM_VARS),
				"case %d: failed assumptions %v are satisfiable with the formula",
				case_i,
				failed,
			)
		}
	}
}

// brute_force_sat tries every assignment of num_vars variables.
@(private = "file")
brute_force_sat :: proc(clauses: [][]int, assumed: []int, num_vars: int) -> bool {
	holds :: proc(x: int, bits: int) -> bool {
		v := abs(x) - 1
		on := bits & (1 << uint(v)) != 0
		return on if x > 0 else !on
	}
	outer: for bits in 0 ..< 1 << uint(num_vars) {
		for x in assumed {
			if !holds(x, bits) {
				continue outer
			}
		}
		for c in clauses {
			ok := false
			for x in c {
				ok ||= holds(x, bits)
			}
			if !ok {
				continue outer
			}
		}
		return true
	}
	return false
}

@(private = "file")
lit_holds :: proc(s: ^loki.Solver, x: int) -> bool {
	v := s.values[abs(x) - 1]
	return v == .True if x > 0 else v == .False
}

@(private = "file")
to_dimacs :: proc(l: Literal) -> int {
	v := int(l) / 2 + 1
	return -v if int(l) % 2 == 1 else v
}
