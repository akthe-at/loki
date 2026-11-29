#+private
package loki

import "core:testing"

// add_counter on every assignment of n literals, n = 1..5: assuming ¬out[j]
// ("not at least j+1") is Sat exactly when at most j of them are true.
@(test)
counter_matches_brute_force :: proc(t: ^testing.T) {
	for n in 1 ..= 5 {
		for bits in 0 ..< 1 << uint(n) {
			m: Model
			defer model_destroy(&m)
			lits := make([]Literal, n)
			defer delete(lits)
			true_count := 0
			for &l, i in lits {
				l = new_bool_var(&m)
				if bits & (1 << uint(i)) != 0 {
					add_clause(&m, l)
					true_count += 1
				} else {
					add_clause(&m, lit_not(l))
				}
			}
			out := add_counter(&m, lits)
			defer delete(out)
			testing.expect_value(t, len(out), n)

			s := solver_make(&m.formula)
			defer solver_destroy(&s)
			for j in 0 ..< n {
				not_at_least := [1]Literal{lit_not(out[j])}
				got := solve_with_assumptions(&s, not_at_least[:])
				want := Result.Sat if true_count <= j else Result.Unsat
				testing.expectf(t, got == want, "n=%d bits=%b: assuming fewer than %d true: got %v, want %v", n, bits, j + 1, got, want)
			}
		}
	}
}

// The counter's size: n(n+1)/2 new variables for n literals.
@(test)
counter_size :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	lits: [6]Literal
	for &l in lits {
		l = new_bool_var(&m)
	}
	out := add_counter(&m, lits[:])
	defer delete(out)
	testing.expect_value(t, m.formula.num_vars, 6 + 6 * 7 / 2)
}
