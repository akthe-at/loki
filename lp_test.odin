#+private
package loki

import "core:math/rand"
import "core:slice"
import "core:testing"

// Small_LP is a random LP kept as plain numbers: rows a[i] . x <= b[i].
@(private = "file")
Small_LP :: struct {
	n, m:   int,
	a:      [5][3]f64,
	b:      [5]f64,
	lo, hi: [3]f64,
	cost:   [3]f64,
}

@(private = "file")
random_small_lp :: proc() -> (p: Small_LP) {
	p.n = 1 + rand.int_max(3)
	p.m = 1 + rand.int_max(5)
	for i in 0 ..< p.m {
		for j in 0 ..< p.n {
			p.a[i][j] = f64(rand.int_max(11) - 5)
		}
		p.b[i] = f64(rand.int_max(21) - 10)
	}
	for j in 0 ..< p.n {
		p.lo[j] = f64(-rand.int_max(6))
		p.hi[j] = p.lo[j] + f64(rand.int_max(9))
		p.cost[j] = f64(rand.int_max(7) - 3)
	}
	return p
}

// lp_of builds p as an LP: slack bounds 0..(b minus the row's smallest value
// over the box), which never cut anything off.
@(private = "file")
lp_of :: proc(p: Small_LP) -> LP {
	rows, cols: [dynamic]int
	vals: [dynamic]f64
	defer delete(rows)
	defer delete(cols)
	defer delete(vals)
	for i in 0 ..< p.m {
		for j in 0 ..< p.n {
			if p.a[i][j] != 0 {
				append(&rows, i)
				append(&cols, j)
				append(&vals, p.a[i][j])
			}
		}
	}
	lp := lp_make(p.m, p.n, rows[:], cols[:], vals[:])
	for j in 0 ..< p.n {
		lp.lo[j], lp.hi[j], lp.cost[j] = p.lo[j], p.hi[j], p.cost[j]
	}
	for i in 0 ..< p.m {
		lp.b[i] = p.b[i]
		least: f64
		for j in 0 ..< p.n {
			least += min(p.a[i][j] * p.lo[j], p.a[i][j] * p.hi[j])
		}
		lp.hi[p.n + i] = max(0, p.b[i] - least)
	}
	return lp
}

// brute_lp finds the optimum by trying every vertex: every choice of n
// constraints (rows or bounds) made tight, solved, and kept if feasible.
@(private = "file")
brute_lp :: proc(p: Small_LP) -> (feasible: bool, best: f64) {
	// candidate hyperplanes: rows, then lo and hi of each variable
	planes: [11][3]f64
	rhs: [11]f64
	np := 0
	for i in 0 ..< p.m {
		planes[np] = p.a[i]
		rhs[np] = p.b[i]
		np += 1
	}
	for j in 0 ..< p.n {
		planes[np][j] = 1
		rhs[np] = p.lo[j]
		np += 1
		planes[np][j] = 1
		rhs[np] = p.hi[j]
		np += 1
	}
	pick: [3]int
	for {
		// solve the n x n system of the picked planes
		mat: [3][4]f64
		for r in 0 ..< p.n {
			for c in 0 ..< p.n {
				mat[r][c] = planes[pick[r]][c]
			}
			mat[r][p.n] = rhs[pick[r]]
		}
		ok := true
		for c in 0 ..< p.n {
			piv := -1
			for r in c ..< p.n {
				if abs(mat[r][c]) > 1e-9 {
					piv = r
					break
				}
			}
			if piv < 0 {
				ok = false
				break
			}
			mat[c], mat[piv] = mat[piv], mat[c]
			for r in 0 ..< p.n {
				if r != c {
					f := mat[r][c] / mat[c][c]
					for k in 0 ..= p.n {
						mat[r][k] -= f * mat[c][k]
					}
				}
			}
		}
		if ok {
			x: [3]f64
			for c in 0 ..< p.n {
				x[c] = mat[c][p.n] / mat[c][c]
			}
			for j in 0 ..< p.n {
				ok &&= x[j] >= p.lo[j] - 1e-7 && x[j] <= p.hi[j] + 1e-7
			}
			for i in 0 ..< p.m {
				s: f64
				for j in 0 ..< p.n {
					s += p.a[i][j] * x[j]
				}
				ok &&= s <= p.b[i] + 1e-7
			}
			if ok {
				v: f64
				for j in 0 ..< p.n {
					v += p.cost[j] * x[j]
				}
				if !feasible || v < best {
					best = v
				}
				feasible = true
			}
		}
		// next choice of n planes, increasing
		k := p.n - 1
		for k >= 0 {
			pick[k] += 1
			if pick[k] <= np - (p.n - k) {
				for kk in k + 1 ..< p.n {
					pick[kk] = pick[kk - 1] + 1
				}
				break
			}
			k -= 1
		}
		if k < 0 {
			return feasible, best
		}
	}
}

// lagrangian is the bound the row multipliers mu (>= 0) give on the
// objective: for any x in the box, cost . x >= cost . x + mu . (A x - b),
// whose smallest value over the box is this.
@(private = "file")
lagrangian :: proc(p: Small_LP, mu: []f64) -> f64 {
	v: f64
	for i in 0 ..< p.m {
		v -= mu[i] * p.b[i]
	}
	for j in 0 ..< p.n {
		c := p.cost[j]
		for i in 0 ..< p.m {
			c += mu[i] * p.a[i][j]
		}
		v += min(c * p.lo[j], c * p.hi[j])
	}
	return v
}

// farkas_proves reports whether the rows, combined with multipliers mu >= 0,
// give a sum whose smallest value over the box is already past its bound.
@(private = "file")
farkas_proves :: proc(p: Small_LP, mu: []f64) -> bool {
	least, bound: f64
	for i in 0 ..< p.m {
		bound += mu[i] * p.b[i]
	}
	for j in 0 ..< p.n {
		c: f64
		for i in 0 ..< p.m {
			c += mu[i] * p.a[i][j]
		}
		least += min(c * p.lo[j], c * p.hi[j])
	}
	return least > bound + 1e-9
}

// The dual simplex against brute force on 3,000 random LPs: the same status
// and optimum; at an optimum, the duals (as the propagator clips them) prove
// the optimum is a lower bound; when infeasible, the Farkas row (with one of
// its signs, negatives dropped) proves it. A second solve after tightening a
// bound starts from the old basis and must agree with brute force too.
@(test)
lp_dual_simplex_matches_brute_force :: proc(t: ^testing.T) {
	rand.reset(42)
	for round in 0 ..< 3000 {
		p := random_small_lp()
		lp := lp_of(p)
		defer lp_destroy(&lp)

		for pass in 0 ..< 2 {
			if pass == 1 {
				// tighten one variable's bounds and solve again, warm
				j := rand.int_max(p.n)
				if p.hi[j] > p.lo[j] {
					p.lo[j] += 1
					lp.lo[j] = p.lo[j]
				}
			}
			feasible, best := brute_lp(p)
			status := lp_solve(&lp, 1000)
			if !testing.expectf(
				t,
				status != .Iteration_Limit,
				"round %d pass %d: iteration limit",
				round,
				pass,
			) {
				return
			}
			if !testing.expectf(
				t,
				(status == .Optimal) == feasible,
				"round %d pass %d: %v, brute force feasible %v",
				round,
				pass,
				status,
				feasible,
			) {
				return
			}
			mu: [5]f64
			if feasible {
				got := lp_objective(&lp)
				if !testing.expectf(
					t,
					abs(got - best) < 1e-6,
					"round %d pass %d: optimum %v, want %v",
					round,
					pass,
					got,
					best,
				) {
					return
				}
				for i in 0 ..< p.m {
					mu[i] = max(0, -lp.y[i])
				}
				bound := lagrangian(p, mu[:p.m])
				testing.expectf(
					t,
					abs(bound - best) < 1e-6,
					"round %d pass %d: dual bound %v, optimum %v",
					round,
					pass,
					bound,
					best,
				)
			} else {
				proved := false
				for sign in ([2]f64{1, -1}) {
					for i in 0 ..< p.m {
						mu[i] = max(0, sign * lp.rho[i])
					}
					proved ||= farkas_proves(p, mu[:p.m])
				}
				testing.expectf(
					t,
					proved,
					"round %d pass %d: the Farkas row proves nothing",
					round,
					pass,
				)
			}
		}
	}
}

// Every constraint lp_combine derives holds in every solution of the model,
// whatever multipliers it's given: random models over two integers (with
// holes) and two Booleans, with negative literals, enforcement switched on or
// off, and random multipliers, against every assignment. This is what keeps
// floating point out of learned clauses: the LP only chooses multipliers.
@(test)
lp_derived_constraints_hold_in_every_solution :: proc(t: ^testing.T) {
	rand.reset(9)
	for round in 0 ..< 400 {
		m: Model
		defer model_destroy(&m)
		x := new_int_var_from_values(&m, {-2, 0, 1, 3})
		y := new_int_var(&m, -1, 2)
		a := new_bool_var(&m)
		b := new_bool_var(&m)
		e := new_bool_var(&m)
		for _ in 0 ..< 1 + rand.int_max(3) {
			coefs := []int{rand.int_max(7) - 3, rand.int_max(7) - 3}
			k := rand.int_max(11) - 5
			enf: []Literal = {e} if rand.int_max(3) == 0 else nil
			add_int_linear(&m, {x, y}, coefs, Linear_Op(rand.int_max(3)), k, enf)
		}
		la := a if rand.int_max(2) == 0 else lit_not(a)
		add_linear(&m, {la, b}, {rand.int_max(5) + 1, rand.int_max(5) - 2}, .Le, rand.int_max(4))
		add_int_sum(
			&m,
			{lit_not(b)},
			{rand.int_max(5) - 2},
			{y},
			{rand.int_max(5) - 2},
			.Le,
			rand.int_max(5) - 1,
			nil,
		)

		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		s.linearization_level = 2 // every sum, Boolean-only ones too
		lp_init(&s)
		s.lp_ready = true
		if rand.int_max(2) == 0 {
			// switch e on, so enforced rows count with their own bound
			new_decision_level(&s)
			assign(&s, e, NO_REASON)
			propagate(&s)
		}

		mu := make([]f64, len(s.lp_rows))
		defer delete(mu)
		for &v in mu {
			v = rand.float64() * 3 if rand.int_max(3) != 0 else 0
		}
		c, ok := lp_combine(&s, mu, f64(1 + rand.int_max(1000)))
		if !ok {
			continue
		}
		append(&s.lp_pool, c)
		append(&s.lp_pool_level, 0)

		// every assignment of x, y, a, b, e that satisfies the model
		// satisfies c
		asg := make([]bool, m.formula.num_vars)
		defer delete(asg)
		values := make([]int, len(m.formula.int_domains))
		defer delete(values)
		for xv in ([]int{-2, 0, 1, 3}) {
			for yv in -1 ..= 2 {
				for mask in 0 ..< 8 {
					asg[lit_var(a)] = mask & 1 != 0
					asg[lit_var(b)] = mask & 2 != 0
					asg[lit_var(e)] = mask & 4 != 0
					values[x], values[y] = xv, yv
					holds := true
					for l in m.formula.linears {
						holds &&= linear_satisfied(l, asg)
					}
					for il in m.formula.int_linears {
						holds &&= int_linear_satisfied(il, asg, values)
					}
					if holds && !int_linear_satisfied(c, asg, values) {
						testing.expectf(
							t,
							false,
							"round %d: x=%d y=%d mask %b breaks the derived %v",
							round,
							xv,
							yv,
							mask,
							c,
						)
						return
					}
				}
			}
		}
	}
}

// The relaxation's rows, exactly: a Boolean ¬b is 1 - b, so 3a + 2¬b <= 4 is
// 3a - 2b <= 2; an integer sum is copied as it is.
@(test)
lp_rows_are_written_exactly :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	x := new_int_var(&m, 0, 5)
	y := new_int_var(&m, 0, 5)
	add_linear(&m, {a, lit_not(b)}, {3, 2}, .Le, 4)
	add_int_linear(&m, {x, y}, {2, -1}, .Le, 5)

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	lp_init(&s)
	s.lp_ready = true
	if !testing.expect_value(t, len(s.lp_rows), 2) {
		return
	}
	r0, r1 := s.lp_rows[0], s.lp_rows[1]
	testing.expect_value(t, r0.rhs, 2)
	testing.expect(t, slice.equal(s.lp_row_coefs[r0.start:r0.end], []int{3, -2}))
	testing.expect_value(t, s.lp_cols[s.lp_row_cols[r0.start + 1]].v, lit_var(b))
	testing.expect_value(t, r1.rhs, 5)
	testing.expect(t, slice.equal(s.lp_row_coefs[r1.start:r1.end], []int{2, -1}))
	testing.expect_value(t, r0.least, -2)
	testing.expect_value(t, r0.most, 3)
}

// 2x + 2y <= 3 over integers is x + y <= 1: divided by the gcd, k rounded down.
@(test)
lp_combine_rounds_down :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 5)
	y := new_int_var(&m, 0, 5)
	add_int_linear(&m, {x, y}, {2, 2}, .Le, 3)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	lp_init(&s)
	s.lp_ready = true

	c, ok := lp_combine(&s, {1}, 7) // 7 * (2x + 2y <= 3), then / 14
	testing.expect(t, ok)
	append(&s.lp_pool, c)
	append(&s.lp_pool_level, 0)
	testing.expect(t, slice.equal(c.coefs, []int{1, 1}))
	testing.expect_value(t, c.k, 1)
}

// a + b, b + c, a + c each at most 1, and a + b + c at least 2, all only while
// e holds: bounds alone see nothing wrong, but the LP adds the first three
// (2(a + b + c) <= 3) and finds a conflict whose clause is just ¬e. The
// answer is Sat, with e false; a conflict clause that lost ¬e would say Unsat.
@(test)
lp_conflict_under_a_switch :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	e := new_bool_var(&m) // variable 0: decided first, true first
	a := new_int_var(&m, 0, 1)
	b := new_int_var(&m, 0, 1)
	c := new_int_var(&m, 0, 1)
	add_int_linear(&m, {a, b}, nil, .Le, 1, {e})
	add_int_linear(&m, {b, c}, nil, .Le, 1, {e})
	add_int_linear(&m, {a, c}, nil, .Le, 1, {e})
	add_int_linear(&m, {a, b, c}, nil, .Ge, 2, {e})

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect_value(t, solve(&s), Result.Sat)
	testing.expect_value(t, lit_value(&s, e), LBool.False)
	testing.expectf(t, s.lp_prunes > 0, "the LP never found the conflict")
}

// A literal the LP set at level 1 keeps its reason when the search backtracks
// to level 1 from deeper: the derived constraint stays in the pool.
@(test)
lp_pool_outlives_deeper_levels :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 9)
	y := new_int_var(&m, 0, 9)
	add_int_linear(&m, {x, y}, {1, 1}, .Le, 9)
	y5 := int_ge(&m, y, 5)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	lp_init(&s)
	s.lp_ready = true

	new_decision_level(&s)
	assign(&s, y5, NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON) // x <= 4 by the sum itself
	// hand lp_use a derived x + y <= 8 (weaker rows, made up for the test): x <= 3
	c := Int_Linear {
		vars  = make([]Int_Var, 2, s.allocator),
		coefs = make([]int, 2, s.allocator),
		k     = 8,
	}
	c.vars[0], c.vars[1] = x, y
	c.coefs[0], c.coefs[1] = 1, 1
	testing.expect_value(t, lp_use(&s, &c), NO_REASON)
	testing.expect_value(t, s.int_enc[x][0].value, 4) // [x >= 4], now false
	x4 := s.int_enc[x][0].lit
	testing.expect_value(t, lit_value(&s, x4), LBool.False)
	testing.expect_value(t, len(s.lp_pool), 1)

	new_decision_level(&s)
	backtrack(&s, 1)
	testing.expect_value(t, len(s.lp_pool), 1)
	testing.expect(
		t,
		slice.equal(reason_lits(&s, lit_var(x4)), []Literal{lit_not(x4), lit_not(y5)}),
	)
	backtrack(&s, 0)
	testing.expect_value(t, len(s.lp_pool), 0)
}

// Coefficients of 2^40: the multipliers of those rows are tiny next to the
// objective's, and scaled so they survive rounding (about 2^58), the sum is
// too big, so lp_derive has to scale down until it fits. The optimum must
// come out right. (Small values, so a broken LP makes this slow, not endless:
// at most about 1,000 rounds.)
@(test)
lp_scales_big_coefficients_down :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	B :: 1 << 40
	N :: 1 << 8
	x := new_int_var(&m, 0, N)
	y := new_int_var(&m, 0, N)
	add_int_linear(&m, {x, y}, {B, B}, .Le, B * (N - 3))
	add_int_linear(&m, {x, y}, {B, -B}, .Le, B * 5)
	result, value, solution := model_maximize(&m, {vars = {x, y}, coefs = {3, 1}})
	defer delete(solution)
	testing.expect_value(t, result, Result.Sat)
	// x + y <= N - 3 and x - y <= 5: x = (N + 2) / 2, y = (N - 8) / 2
	testing.expect_value(t, value, 3 * ((N + 2) / 2) + (N - 8) / 2)
}

// A sum that would pass SUM_LIMIT is refused, so the caller scales down.
// Two rows with multipliers 1 and 0.3: scaled by 2^20 they share no big
// factor, so the gcd can't bring the sum back down. Each coefficient fits on
// its own (about 2^50); the sum's spread over x's range (2^70) doesn't.
@(test)
lp_combine_refuses_sums_that_dont_fit :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 1 << 20)
	y := new_int_var(&m, 0, 1 << 20)
	add_int_linear(&m, {x, y}, {1 << 30, 1}, .Le, 1 << 40)
	add_int_linear(&m, {x, y}, {1, 1}, .Le, 1 << 20)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	lp_init(&s)
	s.lp_ready = true

	_, ok := lp_combine(&s, {1, 0.3}, 1 << 20)
	testing.expect(t, !ok)
	c, ok2 := lp_combine(&s, {1, 0.3}, 1) // 0.3 rounds to 0: the first row alone
	testing.expect(t, ok2)
	append(&s.lp_pool, c)
	append(&s.lp_pool_level, 0)
	testing.expect_value(t, c.k, 1 << 40)
}

// An LP conflict whose literals were all set below the current level: the
// solver backtracks to the level of the last one before analyzing, and
// learns from it there. Here e (level 1) switches on a + b <= 1, b + c <= 1,
// a + c <= 1 and a + b + c >= 2; level 2 decides something unrelated.
@(test)
lp_conflict_below_the_current_level :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	e := new_bool_var(&m)
	other := new_bool_var(&m)
	a := new_int_var(&m, 0, 1)
	b := new_int_var(&m, 0, 1)
	c := new_int_var(&m, 0, 1)
	add_int_linear(&m, {a, b}, nil, .Le, 1, {e})
	add_int_linear(&m, {b, c}, nil, .Le, 1, {e})
	add_int_linear(&m, {a, c}, nil, .Le, 1, {e})
	add_int_linear(&m, {a, b, c}, nil, .Ge, 2, {e})
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	lp_init(&s)
	s.lp_ready = true

	new_decision_level(&s)
	assign(&s, e, NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON) // the LP doesn't run here
	new_decision_level(&s)
	assign(&s, other, NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON)

	testing.expect_value(t, lp_propagate(&s), LP_CONFLICT)
	testing.expect(t, slice.equal(s.lp_conflict[:], []Literal{lit_not(e)}))
	lp_conflict_backjump(&s)
	testing.expect_value(t, decision_level(&s), 1)
	learnt, level := analyze(&s, LP_CONFLICT)
	testing.expect(t, slice.equal(learnt, []Literal{lit_not(e)}))
	testing.expect_value(t, level, 0)
}

// Propagation that uses up the budget without reaching a check inside it
// (a few literals, far under PROPAGATE_CHECK) leaves the LP unstarted.
@(test)
lp_skipped_once_propagation_used_the_budget :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	b := new_bool_var(&m)
	add_clause(&m, b)
	x := new_int_var(&m, 0, 10)
	y := new_int_var(&m, 0, 10)
	add_int_linear(&m, {x, y}, nil, .Ge, 7)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	s.linearization_level = 1
	s.max_deterministic_time = 1e-9 // less than one unit of search work
	testing.expect_value(t, solve(&s), Result.Unknown)
	testing.expect_value(t, s.lp_calls, 0)

	// with the budget, the LP runs at the root
	s2 := solver_make(&m.formula)
	defer solver_destroy(&s2)
	s2.linearization_level = 1
	s2.max_conflicts = 1
	solve(&s2)
	testing.expect(t, s2.lp_calls > 0)
}

