#+private
package loki

import "core:math/rand"
import "core:slice"
import "core:testing"
import "core:time"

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

// The dual simplex against brute force on 3,000 random LPs, half with the
// costs perturbed while solving and half without: the same status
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
		lp.perturb = round % 2 == 0 // both ways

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

// LP_Stop stops a solve once the LP has made at pivots in all.
@(private = "file")
LP_Stop :: struct {
	lp: ^LP,
	at: int,
}

// Zero costs and solves stopped early, on 2,000 random LPs, every other one
// with all its costs 0 (the cost perturbation is then an objective of its
// own). Each is first stopped after 0 to 2 pivots, by the interrupt or by
// the pivot cap, inside the perturbed solve: the true costs must be back.
// Then a solve without a cap goes on from there, and must agree with brute
// force and with an unperturbed solve of the same LP: the same status, the
// optimum (or, without costs, a point inside every row and bound), or a
// Farkas row that proves it infeasible.
@(test)
lp_zero_costs_and_stopped_solves :: proc(t: ^testing.T) {
	rand.reset(7)
	stopped := 0
	for round in 0 ..< 2000 {
		p := random_small_lp()
		if round % 2 == 0 {
			p.cost = {}
		}
		feasible, best := brute_lp(p)
		plain := lp_of(p)
		plain.perturb = false
		plain_status := lp_solve(&plain, 1000)
		lp_destroy(&plain)

		lp := lp_of(p)
		defer lp_destroy(&lp)
		at := rand.int_max(3)
		first: LP_Status
		if round % 4 < 2 {
			stop := LP_Stop{&lp, at}
			lp.interrupt = proc(data: rawptr) -> bool {
				stop := (^LP_Stop)(data)
				return stop.lp.iterations >= stop.at
			}
			lp.interrupt_data = &stop
			first = lp_solve(&lp, 1000)
			lp.interrupt = nil
		} else {
			first = lp_solve(&lp, at)
		}
		stopped += 1 if first == .Iteration_Limit else 0
		for j in 0 ..< p.n + p.m {
			want := p.cost[j] if j < p.n else 0
			if !testing.expectf(
				t,
				lp.cost[j] == want,
				"round %d: cost[%d] = %v after a stop, want %v",
				round,
				j,
				lp.cost[j],
				want,
			) {
				return
			}
		}

		status := lp_solve(&lp, 1000)
		if !testing.expectf(
			t,
			status != .Iteration_Limit &&
			status == plain_status &&
			(status == .Optimal) == feasible,
			"round %d: %v, unperturbed %v, brute force feasible %v",
			round,
			status,
			plain_status,
			feasible,
		) {
			return
		}
		if feasible {
			testing.expectf(
				t,
				abs(lp_objective(&lp) - best) < 1e-6,
				"round %d: optimum %v, want %v",
				round,
				lp_objective(&lp),
				best,
			)
			for j in 0 ..< p.n {
				testing.expectf(
					t,
					p.lo[j] - 1e-6 <= lp.x[j] && lp.x[j] <= p.hi[j] + 1e-6,
					"round %d: x[%d] = %v",
					round,
					j,
					lp.x[j],
				)
			}
			for i in 0 ..< p.m {
				row: f64
				for j in 0 ..< p.n {
					row += p.a[i][j] * lp.x[j]
				}
				testing.expectf(
					t,
					row <= p.b[i] + 1e-6,
					"round %d: row %d at %v, over %v",
					round,
					i,
					row,
					p.b[i],
				)
			}
		} else {
			mu: [5]f64
			proved := false
			for sign in ([2]f64{1, -1}) {
				for i in 0 ..< p.m {
					mu[i] = max(0, sign * lp.rho[i])
				}
				proved ||= farkas_proves(p, mu[:p.m])
			}
			testing.expectf(t, proved, "round %d: the Farkas row proves nothing", round)
		}
	}
	testing.expectf(t, stopped > 200, "only %d solves stopped early", stopped)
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
// 3a - 2b <= 2; an integer sum is copied as it is. At level 2 both are rows
// from the start; at level 1 the Boolean one waits.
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

	{
		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		lp_init(&s)
		s.lp_ready = true
		testing.expect_value(t, len(s.lp_rows), 1)
		if testing.expect_value(t, len(s.lp_waiting), 1) {
			w := s.lp_waiting[0]
			testing.expect(t, slice.equal(s.lp_row_coefs[w.start:w.end], []int{3, -2}))
		}
	}

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	s.linearization_level = 2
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

// A column whose sum cancels to 0 and then comes back counts once: x + y <=
// 3, -x - z <= -1 and -2x - y + z <= -4 add up to -2x <= -2, which is x >= 1
// (x = 2, y = 1, z = 0 meets all three). x cancels after the second row and
// the third brings it back; counted twice, the gcd division would hit it
// twice and leave 0 <= -1, a conflict in a model with solutions.
@(test)
lp_combine_counts_a_column_once :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 5)
	y := new_int_var(&m, 0, 5)
	z := new_int_var(&m, 0, 5)
	add_int_linear(&m, {x, y}, {1, 1}, .Le, 3)
	add_int_linear(&m, {x, z}, {-1, -1}, .Le, -1)
	add_int_linear(&m, {x, y, z}, {-2, -1, 1}, .Le, -4)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	lp_init(&s)
	s.lp_ready = true

	c, ok := lp_combine(&s, {1, 1, 1}, 1)
	testing.expect(t, ok)
	append(&s.lp_pool, c)
	append(&s.lp_pool_level, 0)
	testing.expectf(
		t,
		slice.equal(c.vars, []Int_Var{x}) && slice.equal(c.coefs, []int{-1}),
		"vars %v, coefs %v",
		c.vars,
		c.coefs,
	)
	testing.expect_value(t, c.k, -1)
	for a in s.lp_acc {
		testing.expect_value(t, a, 0) // left clean for the next sum
	}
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

// The first relaxation can reach an optimum after using up the budget. In
// that case keep its result and leave the violated rows for a later solve.
@(test)
lp_leaves_waiting_rows_after_budget :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	c := new_bool_var(&m)
	add_linear(&m, {a, b, c}, nil, .Le, 2)
	add_clause(&m, a, b, c) // the first relaxation's all-false optimum violates it

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	s.linearization_level = 2
	lp_init(&s)
	s.lp_ready = true
	testing.expect_value(t, len(s.lp_waiting), 1)

	// Allow the first LP to start. It spends more than this setting up and
	// computing its optimum, without taking a pivot.
	setup := LP_SPARSE_WORK * (len(s.lp_cols) + len(s.lp_rows))
	s.max_deterministic_time = f64(setup + 1) * LP_WORK_SECONDS
	testing.expect_value(t, solve(&s), Result.Unknown)
	testing.expect_value(t, s.lp_calls, 1)
	testing.expect(t, s.lp_has_solution)
	testing.expect_value(t, s.lp_rows_added, 0)
	testing.expect_value(t, len(s.lp_waiting), 1)

	s.max_deterministic_time = 0
	testing.expect_value(t, solve(&s), Result.Sat)
	testing.expect_value(t, s.lp_rows_added, 1)
}

// Rows added to a solved LP (lp_add_rows): solve with some of the rows, add
// the rest, and solve again from the same basis. The answer must match brute
// force over all the rows, on 3,000 random LPs, and the factored basis must
// still solve with the basis.
@(test)
lp_added_rows_match_brute_force :: proc(t: ^testing.T) {
	rand.reset(7)
	for round in 0 ..< 3000 {
		p := random_small_lp()
		first := p
		first.m = 1 + rand.int_max(p.m)
		lp := lp_of(first)
		defer lp_destroy(&lp)
		lp.perturb = round % 2 == 0 // both ways
		lp_solve(&lp, 1000)

		k := p.m - first.m
		rows, cols: [dynamic]int
		vals: [dynamic]f64
		defer delete(rows)
		defer delete(cols)
		defer delete(vals)
		for i in first.m ..< p.m {
			for j in 0 ..< p.n {
				if p.a[i][j] != 0 {
					append(&rows, i - first.m)
					append(&cols, j)
					append(&vals, p.a[i][j])
				}
			}
		}
		lp_add_rows(&lp, k, rows[:], cols[:], vals[:])
		for i in first.m ..< p.m {
			lp.b[i] = p.b[i]
			least: f64
			for j in 0 ..< p.n {
				least += min(p.a[i][j] * p.lo[j], p.a[i][j] * p.hi[j])
			}
			lp.hi[p.n + i] = max(0, p.b[i] - least)
		}

		// the factored basis solves B z = (each basis column) to a unit vector
		col_vec := make([]f64, lp.m)
		defer delete(col_vec)
		for c in 0 ..< lp.m {
			for &v in col_vec {
				v = 0
			}
			head := lp.head[c]
			if head >= lp.n {
				col_vec[head - lp.n] = 1
			} else {
				for q in lp.col_start[head] ..< lp.col_start[head + 1] {
					col_vec[lp.col_row[q]] = lp.col_val[q]
				}
			}
			lp_ftran(&lp, col_vec)
			for r in 0 ..< lp.m {
				want := 1.0 if r == c else 0.0
				if !testing.expectf(
					t,
					abs(col_vec[r] - want) < 1e-6,
					"round %d: B^-1 B [%d][%d] = %v",
					round,
					r,
					c,
					col_vec[r],
				) {
					return
				}
			}
		}

		feasible, best := brute_lp(p)
		status := lp_solve(&lp, 1000)
		if !testing.expectf(
			t,
			status != .Iteration_Limit && (status == .Optimal) == feasible,
			"round %d: %v, brute force feasible %v",
			round,
			status,
			feasible,
		) {
			return
		}
		if feasible {
			got := lp_objective(&lp)
			if !testing.expectf(
				t,
				abs(got - best) < 1e-6,
				"round %d: optimum %v, want %v",
				round,
				got,
				best,
			) {
				return
			}
		}
	}
}

// At-most-one groups make the LP's bound exact where rows per pair can't:
// two groups of 4 Booleans, every pair in a group excluded by a binary
// clause, maximize the sum. The best is 2, one per group. Pairwise rows
// allow 1/2 each, a sum of 4, and rounding doesn't help (the six rows of a
// group add up to 3 * sum <= 6); one row per group gives 2 exactly. The
// solutions are the same either way: each group row follows from its clauses.
@(test)
lp_cliques_give_the_exact_bound :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x: [2][4]Literal
	for &group in x {
		for &l in group {
			l = new_bool_var(&m)
		}
		for i in 0 ..< 4 {
			for j in i + 1 ..< 4 {
				add_clause(&m, lit_not(group[i]), lit_not(group[j]))
			}
		}
	}
	lits := []Literal{x[0][0], x[0][1], x[0][2], x[0][3], x[1][0], x[1][1], x[1][2], x[1][3]}
	weights := []int{-1, -1, -1, -1, -1, -1, -1, -1}
	gb := goal_bound_make(&m, {lits = lits, weights = weights})

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	s.lp_objective = i32(gb.slack)
	lp_init(&s)
	s.lp_ready = true
	testing.expect_value(t, len(s.lp_waiting), 2) // the two groups, one row each
	testing.expect_value(t, propagate(&s), NO_REASON)
	testing.expect_value(t, lp_propagate(&s), NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON)
	testing.expect_value(t, s.lp_rows_added, 2)
	// the LP itself, with the rows as added (bounds and all): the slack is
	// the cost less its lowest, -2 - -8
	testing.expect(t, abs(lp_objective(&s.lp) - 6) < 1e-6)
	testing.expect_value(t, gb.low + s.int_lb[gb.slack], -2) // the cost can't go below -2
}

// At level 2, a clause waits as the row "sum of its literals >= 1": a literal
// that's in it twice counts once, and a clause with x and ¬x is no row.
@(test)
lp_clause_rows :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	c := new_bool_var(&m)
	add_clause(&m, a, lit_not(b), a, c) // a twice
	add_clause(&m, a, lit_not(a), c) // always true
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	s.linearization_level = 2
	lp_init(&s)
	s.lp_ready = true
	if !testing.expect_value(t, len(s.lp_waiting), 1) {
		return
	}
	row := s.lp_waiting[0]
	// -a - (1 - b) - c <= -1, so -a + b - c <= 0
	testing.expect(t, slice.equal(s.lp_row_coefs[row.start:row.end], []int{-1, 1, -1}))
	testing.expect_value(t, row.rhs, 0)
	cols := s.lp_row_cols[row.start:row.end]
	testing.expect(t, cols[0] != cols[1] && cols[0] != cols[2] && cols[1] != cols[2])
}

// The LU pivots on rows: a basis with 0 where the first pivot would go,
// [[0, 1], [1, 0]], factors, and solves.
@(test)
lp_basis_needs_row_swaps :: proc(t: ^testing.T) {
	// two rows, two columns: column 0 on row 1, column 1 on row 0
	lp := lp_make(2, 2, {1, 0}, {0, 1}, {1, 1})
	defer lp_destroy(&lp)
	lp.head[0], lp.head[1] = 0, 1
	lp.pos[0], lp.pos[1], lp.pos[2], lp.pos[3] = 0, 1, -1, -1
	if !testing.expect(t, lp_refactor(&lp)) {
		return
	}
	v := []f64{3, 5} // B z = v: z[0] (column 0, on row 1) = 5, z[1] = 3
	lp_ftran(&lp, v)
	testing.expect(t, abs(v[0] - 5) < 1e-12 && abs(v[1] - 3) < 1e-12)
}

// find_cliques covers every binary clause, and each group it returns is
// pairwise excluded: random graphs, checked against their clauses.
@(test)
find_cliques_covers_every_pair :: proc(t: ^testing.T) {
	state: u64 = 99
	next :: proc(state: ^u64, below: int) -> int {
		state^ = state^ * 6364136223846793005 + 1442695040888963407
		return int((state^ >> 33) % u64(below))
	}
	for round in 0 ..< 50 {
		f: Formula
		defer formula_destroy(&f)
		n := 5 + next(&state, 30)
		f.num_vars = u32(n)
		excluded := make(map[[2]Literal]bool)
		defer delete(excluded)
		for _ in 0 ..< 3 * n {
			a := Literal(next(&state, 2 * n))
			b := Literal(next(&state, 2 * n))
			if lit_var(a) == lit_var(b) {
				continue
			}
			c := make([]Literal, 2, clause_allocator(&f))
			c[0], c[1] = a, b
			append(&f.clauses, c)
			// (a or b): not a and not b can't both be true
			excluded[{lit_not(a), lit_not(b)}] = true
			excluded[{lit_not(b), lit_not(a)}] = true
		}
		cl, _ := find_cliques(&f)
		defer cliques_destroy(&cl)
		for i in 0 ..< len(cl.start) - 1 {
			group := cl.lits[cl.start[i]:cl.start[i + 1]]
			for a, p in group {
				for b in group[p + 1:] {
					if !testing.expectf(
						t,
						excluded[{a, b}],
						"round %d: %v and %v aren't excluded",
						round,
						a,
						b,
					) {
						return
					}
				}
			}
		}
		for c, ci in f.clauses {
			if !testing.expectf(t, cl.covered[ci], "round %d: clause %d not covered", round, ci) {
				return
			}
			in_one := false
			for i in 0 ..< len(cl.start) - 1 {
				group := cl.lits[cl.start[i]:cl.start[i + 1]]
				in_one ||=
					slice.contains(group, lit_not(c[0])) && slice.contains(group, lit_not(c[1]))
			}
			if !testing.expectf(t, in_one, "round %d: no group has both of clause %d", round, ci) {
				return
			}
		}
	}
}

// Bound flipping: one row over 100 0/1 columns, sum >= 50, minimize the
// sum. The plain ratio test brings the columns in one pivot at a time; with
// bound flipping, the 49 passed on the way flip to 1 and one pivot does it.
@(test)
lp_bound_flipping_takes_one_pivot :: proc(t: ^testing.T) {
	N :: 100
	rows := make([]int, N)
	cols := make([]int, N)
	vals := make([]f64, N)
	defer delete(rows)
	defer delete(cols)
	defer delete(vals)
	for j in 0 ..< N {
		rows[j], cols[j], vals[j] = 0, j, -1 // -sum <= -50
	}
	for perturb in ([2]bool{false, true}) {
		lp := lp_make(1, N, rows, cols, vals)
		defer lp_destroy(&lp)
		lp.perturb = perturb
		for j in 0 ..< N {
			lp.lo[j], lp.hi[j], lp.cost[j] = 0, 1, 1
		}
		lp.b[0] = -50
		lp.hi[N] = 50 // the slack: -50 minus the row's smallest value, -100
		testing.expect_value(t, lp_solve(&lp, 1000), LP_Status.Optimal)
		testing.expect(t, abs(lp_objective(&lp) - 50) < 1e-6)
		testing.expectf(t, lp.iterations <= 2, "perturb %v: %d pivots", perturb, lp.iterations)
	}
}

// The solver's LPs are degenerate (one cost, on the objective), and
// perturbing the costs while solving is what keeps the simplex from stalling
// into Bland's rule, which crawls: on the root LP of a 300-node independent
// set (its at-most-one rows added as they're broken), no pivot stalls with
// it, and about 140 do without, both to the same optimum. And however long a solve runs, the basis is factored again
// every LP_REFACTOR pivots: the eta file never gets longer than that.
@(test)
lp_perturbation_and_refactors :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // it takes about 1 s
	bland: [2]int
	value: [2]f64
	for perturb, run in ([2]bool{false, true}) {
		m: Model
		defer model_destroy(&m)
		N :: 300
		x: [N]Literal
		for &l in x {
			l = new_bool_var(&m)
		}
		state: u64 = 12345
		for _ in 0 ..< 3 * N {
			state = state * 6364136223846793005 + 1442695040888963407
			a := int((state >> 33) % N)
			state = state * 6364136223846793005 + 1442695040888963407
			b := int((state >> 33) % N)
			if a != b {
				add_clause(&m, lit_not(x[a]), lit_not(x[b]))
			}
		}
		w: [N]int
		for &v in w {
			v = -1
		}
		gb := goal_bound_make(&m, {lits = x[:], weights = w[:]})
		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		s.lp_objective = i32(gb.slack)
		lp_init(&s)
		s.lp_ready = true
		if !perturb {
			s.lp.perturb = false // on by default
		}
		lp := &s.lp
		for col in 0 ..< len(s.lp_cols) {
			lo, hi := lp_col_bounds(&s, col)
			lp.lo[col], lp.hi[col] = f64(lo), f64(hi)
		}
		lp.cost[s.lp_col_of_int[gb.slack]] = 1
		for _, i in s.lp_rows {
			lp_set_row(&s, i)
		}
		lp.interrupt = proc(data: rawptr) -> bool {
			lp := (^LP)(data)
			return len(lp.basis.eta_r) > LP_REFACTOR // checked before every pivot
		}
		lp.interrupt_data = lp
		for {
			status := lp_solve(lp, 20_000) // about 1,000 are needed
			if !testing.expectf(
				t,
				status == .Optimal,
				"perturb %v: %v with %d etas",
				perturb,
				status,
				len(lp.basis.eta_r),
			) {
				return
			}
			if !lp_add_violated(&s) {
				break
			}
		}
		bland[run], value[run] = lp.bland, lp_objective(lp)
	}
	testing.expect(t, abs(value[0] - value[1]) < 1e-6)
	testing.expectf(
		t,
		bland[0] > 0,
		"unperturbed, no pivot stalled: the test needs a degenerate LP",
	)
	testing.expectf(t, bland[1] == 0, "perturbed, %d pivots stalled into Bland's rule", bland[1])
}

// roster_lp is a feasibility LP (no costs) shaped like a rotation: people
// by days, each day exactly cover people on, each person on at most cap
// days and never two days running, and one in five person-days off, from
// seed. Every row ties with many others, which is what makes it degenerate.
@(private = "file")
roster_lp :: proc(people, days, cover, cap: int, seed: u64) -> LP {
	rows, cols: [dynamic]int
	vals: [dynamic]f64
	b, least: [dynamic]f64 // by row: its bound, and its smallest value
	defer delete(rows)
	defer delete(cols)
	defer delete(vals)
	defer delete(b)
	defer delete(least)
	term :: proc(rows, cols: ^[dynamic]int, vals: ^[dynamic]f64, r, c: int, v: f64) {
		append(rows, r)
		append(cols, c)
		append(vals, v)
	}
	r := 0
	for d in 0 ..< days {
		for p in 0 ..< people {
			term(&rows, &cols, &vals, r, p * days + d, -1) // at least cover
			term(&rows, &cols, &vals, r + 1, p * days + d, 1) // at most cover
		}
		append(&b, f64(-cover), f64(cover))
		append(&least, f64(-people), 0)
		r += 2
	}
	for p in 0 ..< people {
		for d in 0 ..< days {
			term(&rows, &cols, &vals, r, p * days + d, 1)
		}
		append(&b, f64(cap))
		append(&least, 0)
		r += 1
		for d in 0 ..< days - 1 {
			term(&rows, &cols, &vals, r, p * days + d, 1)
			term(&rows, &cols, &vals, r, p * days + d + 1, 1)
			append(&b, 1)
			append(&least, 0)
			r += 1
		}
	}
	n := people * days
	lp := lp_make(r, n, rows[:], cols[:], vals[:])
	state := seed
	for j in 0 ..< n {
		state = state * 6364136223846793005 + 1442695040888963407
		lp.hi[j] = 0 if (state >> 33) % 5 == 0 else 1
	}
	for i in 0 ..< r {
		lp.b[i] = b[i]
		lp.hi[n + i] = b[i] - least[i]
	}
	return lp
}

// A feasibility LP has no costs at all, and without moved costs every ratio
// test ties: on a 10-person, 30-day roster, the plain dual simplex stalls
// into Bland's rule and takes about 1,900 pivots; perturbed, about 140, none
// stalled. With 500 allowed, only the perturbed solve gets there.
@(test)
lp_perturbation_without_costs :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // it takes well under 1 s
	for perturb in ([2]bool{false, true}) {
		lp := roster_lp(10, 30, 3, 10, 99)
		defer lp_destroy(&lp)
		lp.perturb = perturb
		status := lp_solve(&lp, 500)
		if !perturb {
			testing.expectf(
				t,
				status == .Iteration_Limit,
				"unperturbed: %v in %d pivots: the test needs a degenerate LP",
				status,
				lp.iterations,
			)
			continue
		}
		testing.expectf(
			t,
			status == .Optimal,
			"perturbed: %v after %d pivots",
			status,
			lp.iterations,
		)
		testing.expectf(
			t,
			lp.bland == 0,
			"perturbed: %d pivots stalled into Bland's rule",
			lp.bland,
		)
		for j in 0 ..< lp.n + lp.m {
			testing.expectf(t, lp.cost[j] == 0, "cost[%d] = %v after the solve", j, lp.cost[j])
			testing.expectf(
				t,
				lp.lo[j] - 1e-6 <= lp.x[j] && lp.x[j] <= lp.hi[j] + 1e-6,
				"x[%d] = %v",
				j,
				lp.x[j],
			)
		}
	}
}

// Without costs, the LP's solution is each column as low as the rows allow,
// as the search tries values (it aims integers at the LP's values): here
// nothing holds any column up, so every one ends at 0, even one that an
// earlier solve left at its upper bound.
@(test)
lp_without_costs_goes_low :: proc(t: ^testing.T) {
	N :: 4
	rows := []int{0, 0, 0, 0}
	cols := []int{0, 1, 2, 3}
	vals := []f64{1, 1, 1, 1}
	lp := lp_make(1, N, rows, cols, vals)
	defer lp_destroy(&lp)
	for j in 0 ..< N {
		lp.hi[j] = 4
	}
	lp.b[0] = 6 // sum <= 6
	lp.hi[N] = 6 // the slack: 6 minus the row's smallest value, 0
	lp.at_hi[1] = true // where an earlier solve left it
	testing.expect_value(t, lp_solve(&lp, 100), LP_Status.Optimal)
	for j in 0 ..< N {
		testing.expectf(t, lp.x[j] == 0, "x[%d] = %v", j, lp.x[j])
	}
}

// Dual steepest-edge weights, from the slack basis of an LP that gains no
// rows, are the squared norms of the rows of the basis inverse, exactly but
// for rounding: on the roster LP (about 110 pivots), after every stretch of
// 25 pivots, across refactors, each weight against row i of the inverse
// from a fresh solve; and on random small LPs, with pivots other than 1, and
// a row added after (lp_add_rows).
@(test)
lp_dse_weights_are_the_row_norms :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // it takes well under 1 s
	lp := roster_lp(10, 30, 3, 10, 99)
	defer lp_destroy(&lp)
	built := lp.refactors // lp_make factors the slack basis once
	row := make([]f64, lp.m)
	defer delete(row)
	checked := 0
	for stretch in 0 ..< 8 {
		status := lp_solve(&lp, 25 * (stretch + 1) - lp.iterations)
		for i in 0 ..< lp.m {
			slice.zero(row)
			row[i] = 1
			lp_btran(&lp, row)
			exact := lp_dot(row, row)
			if !testing.expectf(
				t,
				abs(lp.dse_w[i] - exact) <= 1e-6 * max(1, exact),
				"after %d pivots, row %d: weight %v, norm %v",
				lp.iterations,
				i,
				lp.dse_w[i],
				exact,
			) {
				return
			}
			checked += 1
		}
		if status != .Iteration_Limit {
			break
		}
	}
	testing.expectf(
		t,
		lp.iterations > LP_REFACTOR && lp.refactors > built,
		"%d pivots, %d refactors after %d: too few to test the updates across one",
		lp.iterations,
		lp.refactors,
		built,
	)

	// Random LPs, whose pivots aren't 1, stopped after a few pivots; then a
	// random row added: the old rows of the inverse keep their norms, and a
	// new row starts at the reference weight 1.
	rand.reset(11)
	for round in 0 ..< 500 {
		p := random_small_lp()
		small := lp_of(p)
		defer lp_destroy(&small)
		lp_solve(&small, 1 + rand.int_max(4))
		k := 1 if p.n == 1 else 2 // terms in the new row: columns 0 and n - 1
		rows := []int{0, 0}
		cols := []int{0, p.n - 1}
		vals := []f64{f64(1 + rand.int_max(3)), -1}
		lp_add_rows(&small, 1, rows[:k], cols[:k], vals[:k])
		small_row: [6]f64
		for i in 0 ..< small.m {
			slice.zero(small_row[:small.m])
			small_row[i] = 1
			lp_btran(&small, small_row[:small.m])
			exact := lp_dot(small_row[:small.m], small_row[:small.m])
			want := 1.0 if i == small.m - 1 else exact
			if !testing.expectf(
				t,
				abs(small.dse_w[i] - want) <= 1e-6 * max(1, exact),
				"round %d, row %d of %d: weight %v, want %v",
				round,
				i,
				small.m,
				small.dse_w[i],
				want,
			) {
				return
			}
		}
	}
}

// Dual steepest-edge pricing takes fewer pivots than the most infeasible
// row: on the root LP of a 300-node independent set (its at-most-one rows
// added as they're broken), about 600 against 880, to the same optimum.
@(test)
lp_dse_takes_fewer_pivots :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // it takes about 1 s
	pivots: [2]int
	value: [2]f64
	for dse, run in ([2]bool{false, true}) {
		m: Model
		defer model_destroy(&m)
		N :: 300
		x: [N]Literal
		for &l in x {
			l = new_bool_var(&m)
		}
		state: u64 = 12345
		for _ in 0 ..< 3 * N {
			state = state * 6364136223846793005 + 1442695040888963407
			a := int((state >> 33) % N)
			state = state * 6364136223846793005 + 1442695040888963407
			b := int((state >> 33) % N)
			if a != b {
				add_clause(&m, lit_not(x[a]), lit_not(x[b]))
			}
		}
		w: [N]int
		for &v in w {
			v = -1
		}
		gb := goal_bound_make(&m, {lits = x[:], weights = w[:]})
		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		s.lp_objective = i32(gb.slack)
		lp_init(&s)
		s.lp_ready = true
		lp := &s.lp
		lp.dse = dse
		for col in 0 ..< len(s.lp_cols) {
			lo, hi := lp_col_bounds(&s, col)
			lp.lo[col], lp.hi[col] = f64(lo), f64(hi)
		}
		lp.cost[s.lp_col_of_int[gb.slack]] = 1
		for _, i in s.lp_rows {
			lp_set_row(&s, i)
		}
		for {
			status := lp_solve(lp, 20_000)
			if !testing.expectf(t, status == .Optimal, "dse %v: %v", dse, status) {
				return
			}
			if !lp_add_violated(&s) {
				break
			}
		}
		pivots[run], value[run] = lp.iterations, lp_objective(lp)
	}
	testing.expectf(t, abs(value[0] - value[1]) < 1e-6, "optima %v and %v", value[0], value[1])
	testing.expectf(
		t,
		pivots[1] < pivots[0] * 3 / 4,
		"%d pivots with dual steepest edge, %d without",
		pivots[1],
		pivots[0],
	)
}

// LP_Oracle checks, before each pivot, the values lp_dual keeps up to date
// against values worked out afresh for the same basis (as lp_compute would,
// but without changing the LP): the reduced costs, the nonbasic columns at
// their bounds, and the basic values; and that the last pivot's flips were
// all of nonbasic columns (a list left over from an earlier pivot could hold
// one that has entered the basis since).
@(private = "file")
LP_Oracle :: struct {
	lp:     ^LP,
	checks: int,
	flips:  int,
	stale:  int, // flips of basic columns
	worst:  f64,
	y, rhs: []f64,
}

@(private = "file")
lp_oracle_check :: proc(data: rawptr) -> bool {
	o := (^LP_Oracle)(data)
	lp := o.lp
	m, n := lp.m, lp.n
	o.flips += len(lp.flips) // the last pivot's
	for j in lp.flips {
		o.stale += 1 if lp.pos[j] >= 0 else 0
	}
	for r in 0 ..< m {
		o.y[r] = lp.cost[lp.head[r]]
	}
	lp_btran(lp, o.y[:m])
	copy(o.rhs[:m], lp.b)
	for j in 0 ..< n + m {
		if lp.pos[j] >= 0 {
			continue
		}
		dj := lp.cost[j]
		if j >= n {
			dj -= o.y[j - n]
			o.rhs[j - n] -= lp.x[j]
		} else {
			for p in lp.col_start[j] ..< lp.col_start[j + 1] {
				dj -= o.y[lp.col_row[p]] * lp.col_val[p]
				o.rhs[lp.col_row[p]] -= lp.col_val[p] * lp.x[j]
			}
		}
		o.worst = max(o.worst, abs(dj - lp.d[j]) / (1 + abs(dj)))
		bound := lp.hi[j] if lp.at_hi[j] else lp.lo[j]
		o.worst = max(o.worst, abs(lp.x[j] - bound) / (1 + abs(bound)))
	}
	lp_ftran(lp, o.rhs[:m])
	for i in 0 ..< m {
		v := lp.x[lp.head[i]]
		o.worst = max(o.worst, abs(v - o.rhs[i]) / (1 + abs(o.rhs[i])))
	}
	o.checks += 1
	return false
}

// The values the dual simplex updates after each pivot (lp_pivot_values)
// match the ones lp_compute would work out afresh, before every pivot: on
// the root LP of a 300-node independent set (with an objective, so bound
// flips; its rows added as they're broken) and on the roster LP (no costs).
@(test)
lp_pivot_values_match_a_fresh_compute :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // it takes about 1 s
	// the independent set
	{
		m: Model
		defer model_destroy(&m)
		N :: 300
		x: [N]Literal
		for &l in x {
			l = new_bool_var(&m)
		}
		state: u64 = 12345
		for _ in 0 ..< 3 * N {
			state = state * 6364136223846793005 + 1442695040888963407
			a := int((state >> 33) % N)
			state = state * 6364136223846793005 + 1442695040888963407
			b := int((state >> 33) % N)
			if a != b {
				add_clause(&m, lit_not(x[a]), lit_not(x[b]))
			}
		}
		w: [N]int
		for &v in w {
			v = -1
		}
		gb := goal_bound_make(&m, {lits = x[:], weights = w[:]})
		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		s.lp_objective = i32(gb.slack)
		lp_init(&s)
		s.lp_ready = true
		lp := &s.lp
		for col in 0 ..< len(s.lp_cols) {
			lo, hi := lp_col_bounds(&s, col)
			lp.lo[col], lp.hi[col] = f64(lo), f64(hi)
		}
		lp.cost[s.lp_col_of_int[gb.slack]] = 1
		for _, i in s.lp_rows {
			lp_set_row(&s, i)
		}
		o := LP_Oracle {
			lp = lp,
		}
		defer delete(o.y)
		defer delete(o.rhs)
		for {
			delete(o.y)
			delete(o.rhs)
			o.y = make([]f64, lp.m)
			o.rhs = make([]f64, lp.m)
			lp.interrupt, lp.interrupt_data = lp_oracle_check, &o
			status := lp_solve(lp, 20_000)
			if !testing.expectf(t, status == .Optimal, "independent set: %v", status) {
				return
			}
			if !lp_add_violated(&s) {
				break
			}
		}
		testing.expectf(
			t,
			o.worst < 1e-7 && o.stale == 0,
			"independent set: off by %v, %d flips of basic columns",
			o.worst,
			o.stale,
		)
		testing.expectf(
			t,
			o.checks > 300 && o.flips > 0,
			"independent set: %d checks, %d flips: too few to test",
			o.checks,
			o.flips,
		)
	}
	// the roster
	{
		lp := roster_lp(10, 30, 3, 10, 99)
		defer lp_destroy(&lp)
		o := LP_Oracle {
			lp  = &lp,
			y   = make([]f64, lp.m),
			rhs = make([]f64, lp.m),
		}
		defer delete(o.y)
		defer delete(o.rhs)
		lp.interrupt, lp.interrupt_data = lp_oracle_check, &o
		testing.expect_value(t, lp_solve(&lp, 20_000), LP_Status.Optimal)
		testing.expectf(t, o.worst < 1e-7, "roster: off by %v", o.worst)
		testing.expectf(t, o.checks > 100, "roster: %d checks: too few to test", o.checks)
	}
}

// The factored basis solves with B and B^T, after any number of eta
// updates: random sparse LPs, random bases of slack and structural columns,
// then pivots. Every basis column solves to its unit vector (lp_ftran), and
// lp_btran's y has y^T B = c.
@(test)
lp_basis_solves :: proc(t: ^testing.T) {
	rand.reset(11)
	for round in 0 ..< 300 {
		m := 2 + rand.int_max(12)
		n := 2 + rand.int_max(12)
		rows, cols: [dynamic]int
		vals: [dynamic]f64
		defer delete(rows)
		defer delete(cols)
		defer delete(vals)
		for i in 0 ..< m {
			for j in 0 ..< n {
				if rand.int_max(3) == 0 {
					append(&rows, i)
					append(&cols, j)
					append(&vals, f64(rand.int_max(9) - 4) + 0.5)
				}
			}
		}
		lp := lp_make(m, n, rows[:], cols[:], vals[:])
		defer lp_destroy(&lp)
		vec := make([]f64, m)
		defer delete(vec)
		column :: proc(lp: ^LP, j: int, out: []f64) {
			for &v in out {
				v = 0
			}
			if j >= lp.n {
				out[j - lp.n] = 1
			} else {
				for p in lp.col_start[j] ..< lp.col_start[j + 1] {
					out[lp.col_row[p]] = lp.col_val[p]
				}
			}
		}
		// pivots: a random nonbasic column into a random position where it can go
		for _ in 0 ..< 3 * m {
			q := rand.int_max(n + m)
			if lp.pos[q] >= 0 {
				continue
			}
			column(&lp, q, vec)
			lp_ftran(&lp, vec)
			r := rand.int_max(m)
			if abs(vec[r]) < 0.1 {
				continue
			}
			if rand.int_max(4) == 0 {
				// sometimes a refactor instead of an eta
				lp.pos[lp.head[r]] = -1
				lp.head[r], lp.pos[q] = q, r
				if !lp_refactor(&lp) {
					lp_reset_basis(&lp)
				}
			} else {
				lp_eta_push(&lp, r, vec)
				lp.pos[lp.head[r]] = -1
				lp.head[r], lp.pos[q] = q, r
			}

			for c in 0 ..< m {
				column(&lp, lp.head[c], vec)
				lp_ftran(&lp, vec)
				for r2 in 0 ..< m {
					want := 1.0 if r2 == c else 0.0
					if !testing.expectf(
						t,
						abs(vec[r2] - want) < 1e-7,
						"round %d: B^-1 B [%d][%d] = %v",
						round,
						r2,
						c,
						vec[r2],
					) {
						return
					}
				}
			}
			cost := make([]f64, m)
			defer delete(cost)
			for &v in cost {
				v = f64(rand.int_max(7) - 3)
			}
			y := make([]f64, m)
			defer delete(y)
			copy(y, cost)
			lp_btran(&lp, y)
			for c in 0 ..< m {
				column(&lp, lp.head[c], vec)
				dot := 0.0
				for i in 0 ..< m {
					dot += y[i] * vec[i]
				}
				if !testing.expectf(
					t,
					abs(dot - cost[c]) < 1e-7,
					"round %d: (y^T B)[%d] = %v, want %v",
					round,
					c,
					dot,
					cost[c],
				) {
					return
				}
			}
		}
	}
}

// Markowitz pivoting keeps the LU sparse: an arrowhead matrix (a full first
// row and column, and the diagonal) fills in completely if the corner goes
// first, and not at all if it goes last.
@(test)
lp_basis_keeps_the_lu_sparse :: proc(t: ^testing.T) {
	K :: 60
	rows, cols: [dynamic]int
	vals: [dynamic]f64
	defer delete(rows)
	defer delete(cols)
	defer delete(vals)
	for i in 0 ..< K {
		for j in 0 ..< K {
			if i == j || i == 0 || j == 0 {
				append(&rows, i)
				append(&cols, j)
				append(&vals, 4.0 if i == j else 1.0)
			}
		}
	}
	lp := lp_make(K, K, rows[:], cols[:], vals[:])
	defer lp_destroy(&lp)
	for c in 0 ..< K {
		lp.pos[lp.head[c]] = -1
		lp.head[c], lp.pos[c] = c, c
	}
	if !testing.expect(t, lp_refactor(&lp)) {
		return
	}
	factor := len(lp.basis.l_idx) + len(lp.basis.u_idx) + lp.basis.k
	testing.expectf(t, factor <= 3 * K, "the LU has %d nonzeros, the matrix %d", factor, 3 * K - 2)
}

// lp_phase: a Boolean is tried first at the side of 1/2 the LP's optimum puts
// it on, over its saved phase. Minimizing 5 * ¬a, the LP has a = 1; a's saved
// phase says false. With lp_phase the first solution has a, without it the
// phase wins.
@(test)
lp_phase_guides_booleans :: proc(t: ^testing.T) {
	for on in ([2]bool{false, true}) {
		m: Model
		defer model_destroy(&m)
		a := new_bool_var(&m)
		b := new_bool_var(&m)
		add_clause(&m, a, b) // something to search
		gb := goal_bound_make(&m, {lits = {lit_not(a)}, weights = {5}})
		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		s.lp_objective = i32(gb.slack)
		s.lp_phase = on
		solver_set_phase(&s, lit_not(a))
		testing.expect_value(t, solve(&s), Result.Sat)
		testing.expectf(
			t,
			(s.values[lit_var(a)] == .True) == on,
			"lp_phase %v: a = %v",
			on,
			s.values[lit_var(a)],
		)
	}
}

// The root policies, on the root LP of a 2,000-node independent set (4,000
// or so at-most-one rows, about 2,400 pivots and 1 unit to its optimum):
// .Capped stops at LP_ROOT_ITERATIONS; .Full loads every waiting row and runs
// past the cap to the optimum within LP_ROOT_WORK; near the end of its
// allowance it stops at the allowance; with it spent, level 0 gets what any
// node gets. Under a deterministic budget the allowance is LP_ROOT_SHARE of
// what's left, at most LP_ROOT_WORK: a 1-unit budget stops this root short,
// a 1,000-unit one doesn't.
@(test)
lp_root_policies :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second) // about 8 s
	root_work := LP_ROOT_WORK
	allowance := int(root_work / LP_WORK_SECONDS)
	Case :: enum {
		Capped,
		Full,
		Nearly_Spent,
		Spent,
		Short_Budget,
		Long_Budget,
	}
	for c in Case {
		m: Model
		defer model_destroy(&m)
		N :: 2000
		x: [N]Literal
		for &l in x {
			l = new_bool_var(&m)
		}
		state: u64 = 12345
		for _ in 0 ..< 3 * N {
			state = state * 6364136223846793005 + 1442695040888963407
			a := int((state >> 33) % N)
			state = state * 6364136223846793005 + 1442695040888963407
			b := int((state >> 33) % N)
			if a != b {
				add_clause(&m, lit_not(x[a]), lit_not(x[b]))
			}
		}
		w: [N]int
		for &v in w {
			v = -1
		}
		gb := goal_bound_make(&m, {lits = x[:], weights = w[:]})
		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		s.lp_objective = i32(gb.slack)
		s.lp_root = .Capped if c == .Capped else .Full
		lp_init(&s)
		s.lp_ready = true
		switch c {
		case .Capped, .Full, .Short_Budget, .Long_Budget:
		case .Nearly_Spent:
			s.lp_root_spent = allowance - allowance / 1000 // about 0.012 left
		case .Spent:
			s.lp_root_spent = allowance
		}
		spent_before := s.lp_root_spent
		testing.expect_value(t, propagate(&s), NO_REASON)
		#partial switch c {
		case .Short_Budget:
			// 50 units in: the share is of what's left, not of work_end
			before := 50.0
			s.search_work += int(before / SEARCH_WORK_SECONDS)
			s.work_end = deterministic_time(&s) + 1
		case .Long_Budget:
			s.work_end = deterministic_time(&s) + 1000
		}
		lp_propagate(&s)
		pivots := s.lp.iterations
		share := LP_ROOT_SHARE
		short := int(share / LP_WORK_SECONDS) // the allowance of a 1-unit budget
		switch c {
		case .Capped:
			testing.expectf(t, pivots <= LP_ROOT_ITERATIONS, "capped: %d pivots", pivots)
			testing.expect(t, len(s.lp_waiting) > 0)
		case .Full:
			testing.expect_value(t, len(s.lp_waiting), 0)
			testing.expectf(t, pivots > LP_ROOT_ITERATIONS, "full: %d pivots", pivots)
			testing.expect(t, s.lp_has_solution) // it reached the optimum
			testing.expect_value(t, s.lp_root_allowance, allowance) // no budget: LP_ROOT_WORK
			testing.expect(t, s.lp_root_spent > 0 && s.lp_root_spent < allowance)
		case .Nearly_Spent:
			testing.expect(t, !s.lp_has_solution) // stopped short of the optimum
			// it stops at the allowance, give or take one pivot and setup
			testing.expectf(
				t,
				s.lp_root_spent <= allowance + allowance / 100,
				"spent %d of %d",
				s.lp_root_spent,
				allowance,
			)
			testing.expect(t, s.lp_root_spent > spent_before)
		case .Spent:
			testing.expectf(t, pivots <= LP_ITERATIONS, "spent: %d pivots", pivots)
		case .Short_Budget:
			testing.expectf(
				t,
				abs(s.lp_root_allowance - short) <= short / 1000,
				"allowance %d, want %d",
				s.lp_root_allowance,
				short,
			)
			testing.expect(t, !s.lp_has_solution) // stopped short of the optimum
			testing.expectf(
				t,
				s.lp_root_spent >= short - short / 100 && s.lp_root_spent <= short + short / 100,
				"spent %d of %d",
				s.lp_root_spent,
				short,
			)
			// fixed at the first call: a bigger budget later doesn't give more
			s.work_end = deterministic_time(&s) + 1000
			lp_propagate(&s)
			testing.expectf(
				t,
				s.lp.iterations - pivots <= LP_ITERATIONS,
				"later: %d pivots",
				s.lp.iterations - pivots,
			)
		case .Long_Budget:
			testing.expectf(
				t,
				abs(s.lp_root_allowance - allowance) <= allowance / 1000,
				"allowance %d, want %d",
				s.lp_root_allowance,
				allowance,
			)
			testing.expect(t, s.lp_has_solution)
		}
	}
}

@(test)
lp_lazy_clause_bound :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a, b, c := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
	add_clause(&m, a, lit_not(a), c)
	add_clause(&m, a, lit_not(b), a, c)
	gb := goal_bound_make(&m, {lits = {a, lit_not(b), c}, weights = {5, 3, 4}})
	for enabled in ([2]bool{false, true}) {
		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		s.lp_objective = i32(gb.slack)
		s.lp_clauses = enabled
		lp_init(&s)
		s.lp_ready = true
		testing.expect_value(t, len(s.lp_waiting), int(enabled))
		testing.expect_value(t, propagate(&s), NO_REASON)
		testing.expect_value(t, lp_propagate(&s), NO_REASON)
		testing.expect_value(t, propagate(&s), NO_REASON)
		testing.expect_value(t, gb.low + s.int_lb[gb.slack], 3 if enabled else 0)
		testing.expect(t, !s.lp_cut_round_done)
	}
}

@(test)
lp_bound_selection :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a, b, c := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
	add_clause(&m, a, b)
	flat := goal_bound_make(&m, {lits = {a, b, c}, weights = {-3, 0, 3}})
	weighted := goal_bound_make(&m, {lits = {a, b, c}, weights = {-3, 0, 2}})
	mixed := goal_bound_make(&m, {lits = {a, b}, weights = {2, 3}, vars = {flat.slack}})
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	search := Search {
		lp_bounds = .Adaptive,
	}
	lp_configure_bounds(&s, &search, {flat})
	testing.expect(t, !s.lp_clauses && s.linearization_level == 1)
	lp_configure_bounds(&s, &search, {mixed})
	testing.expect(t, !s.lp_clauses && s.linearization_level == 1)
	lp_configure_bounds(&s, &search, {flat, weighted})
	testing.expect(t, s.lp_clauses && s.linearization_level == 1)
	lp_init(&s)
	testing.expect(t, !s.lp_extra_rows)
	base := solver_make(&m.formula)
	defer solver_destroy(&base)
	lp_init(&base)
	testing.expect_value(t, deterministic_time(&s), deterministic_time(&base))
	testing.expect_value(t, len(s.lp_waiting), len(base.lp_waiting))
	for level in 0 ..= 2 {
		other := solver_make(&m.formula)
		defer solver_destroy(&other)
		lp_configure_bounds(&other, &search, {weighted})
		testing.expect(t, other.lp_clauses && other.linearization_level == 2)
		explicit := Search {
			linearization_level = level,
			lp_bounds           = .Adaptive,
		}
		lp_configure_bounds(&other, &explicit, {weighted})
		testing.expect(t, !other.lp_clauses && other.linearization_level == level)
	}
}

@(test)
lp_priority_refresh_once :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a, b, c := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
	add_clause(&m, a, b, c)
	gb := goal_bound_make(&m, {lits = {a, b, c}})
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	s.lp_clauses = true
	s.lp_objective = i32(gb.slack)
	lp_init(&s)
	testing.expect(t, s.lp_extra_rows)
	testing.expect_value(t, propagate(&s), NO_REASON)
	new_decision_level(&s)
	s.lp.work = 1_000_000_000 // above the LP grace allowance
	testing.expect_value(t, lp_propagate(&s), NO_REASON)
	testing.expect_value(t, s.lp_calls, 0)
	s.lp_refresh = true
	testing.expect_value(t, lp_propagate(&s), NO_REASON)
	testing.expect(t, !s.lp_refresh && s.lp_root_end == 0)
	testing.expect_value(t, propagate(&s), NO_REASON)
	testing.expect_value(t, lp_propagate(&s), NO_REASON)
	testing.expect_value(t, s.lp_calls, 1)
	testing.expect_value(t, s.int_lb[gb.slack], 1)
}
