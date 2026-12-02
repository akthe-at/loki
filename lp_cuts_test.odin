#+private
package loki

import "core:testing"

// Compare both integer rounding rules against exhaustive small assignments,
// including signed coefficients, a negative RHS, and exact multiples.
@(test)
lp_cut_rounding_matches_integer_assignments :: proc(t: ^testing.T) {
	for d in i128(2) ..= 7 {
		for k in i128(-8) ..= 8 {
			r := k - lp_floor_div(k, d) * d
			for a in i128(-6) ..= 6 {
				for b in i128(-6) ..= 6 {
					for mir in ([2]bool{false, true}) {
						ca := lp_cut_round_coef(a, d, r, mir)
						cb := lp_cut_round_coef(b, d, r, mir)
						ck := lp_cut_round_coef(k, d, r, mir)
						for x in i128(0) ..= 3 {
							for y in i128(0) ..= 3 {
								if a * x + b * y <= k && ca * x + cb * y > ck {
									testing.expectf(
										t,
										false,
										"cut rejected (%v,%v): %v*x + %v*y <= %v, divisor %v, MIR %v",
										x,
										y,
										a,
										b,
										k,
										d,
										mir,
									)
									return
								}
							}
						}
					}
				}
			}
		}
	}
	testing.expect_value(t, lp_cut_round_coef(2, 3, 1, false), i128(0))
	testing.expect_value(t, lp_cut_round_coef(2, 3, 1, true), i128(1))
}

// The triangle relaxation has benefit 1.5, while enumeration gives 1. Test
// the new rows themselves against every feasible assignment and re-solve.
@(test)
lp_cut_triangle_matches_brute_force :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_bool_var(&m)
	y := new_bool_var(&m)
	z := new_bool_var(&m)
	add_linear(&m, {x, y}, nil, .Le, 1)
	add_linear(&m, {y, z}, nil, .Le, 1)
	add_linear(&m, {z, x}, nil, .Le, 1)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	s.linearization_level = 2
	lp_init(&s)
	lp := &s.lp
	for i in 0 ..< lp.n {
		lp.hi[i], lp.cost[i] = 1, -1
	}
	for _, i in s.lp_rows {
		lp_set_row(&s, i)
	}
	if !testing.expect_value(t, lp_solve(lp, 50), LP_Status.Optimal) {
		return
	}
	if !testing.expect(t, abs(lp_objective(lp) + 1.5) < LP_TOL) {
		return
	}
	first := len(s.lp_waiting)
	if !testing.expect(t, lp_cut_round(&s), "no cut found at the fractional vertex") {
		return
	}
	best := 0
	for mask in 0 ..< 8 {
		values: [3]bool
		for &value, j in values {
			value = mask & (1 << uint(j)) != 0
		}
		if !formula_satisfied(m.formula, values[:]) {
			continue
		}
		best = max(best, int(values[0]) + int(values[1]) + int(values[2]))
		for row in s.lp_waiting[first:] {
			sum := 0
			for i in row.start ..< row.end {
				col := s.lp_cols[s.lp_row_cols[i]]
				sum += s.lp_row_coefs[i] * int(values[col.v])
			}
			if !testing.expectf(t, sum <= row.rhs, "cut rejects feasible mask %d", mask) {
				return
			}
		}
	}
	if !testing.expect(t, lp_add_violated(&s)) ||
	   !testing.expect_value(t, lp_solve(lp, 50), LP_Status.Optimal) {
		return
	}
	lp_compute(lp)
	testing.expectf(
		t,
		abs(lp_objective(lp) + f64(best)) < LP_TOL,
		"cut LP objective: %v",
		lp_objective(lp),
	)
}

@(test)
lp_cuts_in_level_two_root :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_bool_var(&m)
	y := new_bool_var(&m)
	z := new_bool_var(&m)
	add_linear(&m, {x, y}, nil, .Ge, 1)
	add_linear(&m, {y, z}, nil, .Ge, 1)
	add_linear(&m, {z, x}, nil, .Ge, 1)
	for level in 1 ..= 2 {
		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		s.linearization_level = level
		if !testing.expect_value(t, solve(&s), Result.Sat) {
			return
		}
		testing.expect_value(t, s.lp_cut_round_done, level == 2)
		if level == 2 {
			testing.expect(t, len(s.lp_rows) > 3, "no cut was installed in the root LP")
		}
	}
}

@(test)
lp_mir_checks_signed_bounds :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, -2, 2)
	y := new_int_var(&m, 0, 3)
	add_int_linear(&m, {x, y}, {3, -2}, .Le, -8)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	s.linearization_level = 2
	lp_init(&s)
	lp := &s.lp
	x_col, y_col := s.lp_col_of_int[x], s.lp_col_of_int[y]
	lp.lo[x_col], lp.hi[x_col] = -2, 2
	lp.lo[y_col], lp.hi[y_col] = 0, 3
	lp.cost[x_col] = -1
	lp_set_row(&s, 0)
	if !testing.expect_value(t, lp_solve(lp, 50), LP_Status.Optimal) ||
	   !testing.expect(t, abs(lp.x[x_col] - (-2.0 / 3.0)) < LP_TOL) ||
	   !testing.expect(t, lp_cut_round(&s)) {
		return
	}
	best := -3
	for ix in -2 ..= 2 {
		for iy in 0 ..= 3 {
			if 3 * ix - 2 * iy > -8 {
				continue
			}
			best = max(best, ix)
			for row in s.lp_waiting {
				activity := 0
				for p in row.start ..< row.end {
					value := ix if s.lp_row_cols[p] == int(x_col) else iy
					activity += s.lp_row_coefs[p] * value
				}
				if !testing.expectf(t, activity <= row.rhs, "cut rejects (%d,%d)", ix, iy) {
					return
				}
			}
		}
	}
	if !testing.expect(t, lp_add_violated(&s)) ||
	   !testing.expect_value(t, lp_solve(lp, 50), LP_Status.Optimal) {
		return
	}
	lp_compute(lp)
	testing.expectf(t, abs(lp.x[x_col] - f64(best)) < LP_TOL, "cut LP value: %v", lp.x[x_col])
}
