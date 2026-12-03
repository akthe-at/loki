package tests

import loki ".."
import "base:runtime"
import "core:math/rand"
import "core:slice"
import "core:testing"

// value_lits returns x's bound literal for every value above its smallest,
// making them: values[i] is a value of x and lits[i] its [x >= values[i]].
@(private = "file")
value_lits :: proc(m: ^loki.Model, x: loki.Int_Var, values: []int) -> []loki.Literal {
	lits := make([]loki.Literal, len(values) - 1)
	for &l, i in lits {
		l = loki.int_ge(m, x, values[i + 1])
	}
	return lits
}

// An integer variable costs no Boolean variables and no clauses until a bound
// literal is asked for; then each one is made once.
@(test)
int_var_makes_literals_only_when_asked :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 3, 6)

	testing.expect(t, slice.equal(m.formula.int_domains[x], []loki.Interval{{3, 6}}))
	testing.expect_value(t, m.formula.num_vars, 0)
	testing.expect_value(t, len(m.formula.clauses), 0)

	ge5 := loki.int_ge(&m, x, 5)
	testing.expect_value(t, m.formula.num_vars, 1)
	testing.expect_value(t, loki.int_ge(&m, x, 5), ge5)
	testing.expect_value(t, m.formula.num_vars, 1)
	testing.expect_value(t, len(m.formula.clauses), 0) // no chain clauses: the solver knows the order
	testing.expect(t, slice.equal(m.formula.int_lits[:], []loki.Int_Lit{{x, 5, ge5}}))
}

@(test)
int_var_from_values_sorts_and_merges_runs :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var_from_values(&m, {5, 0, 9, 2, 5, 3, 4, 0})
	testing.expectf(
		t,
		slice.equal(m.formula.int_domains[x], []loki.Interval{{0, 0}, {2, 5}, {9, 9}}),
		"domain %v",
		m.formula.int_domains[x],
	)
}

@(test)
int_bound_literals_handle_ends_and_holes :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var_from_values(&m, {0, 2, 3, 4, 5, 9})

	yes := loki.int_ge(&m, x, 0) // at or below the smallest: always true
	testing.expect_value(t, loki.int_ge(&m, x, -7), yes)
	ge2 := loki.int_ge(&m, x, 2)
	testing.expect_value(t, loki.int_ge(&m, x, 1), ge2) // hole: same as >= 2
	ge9 := loki.int_ge(&m, x, 9)
	testing.expect_value(t, loki.int_ge(&m, x, 6), ge9) // hole: same as >= 9
	testing.expect_value(t, loki.int_ge(&m, x, 10), loki.lit_not(yes))
	testing.expect_value(t, loki.int_le(&m, x, 8), loki.lit_not(ge9))
	testing.expect_value(t, loki.int_le(&m, x, 1), loki.lit_not(ge2))
	testing.expect_value(t, loki.int_le(&m, x, 9), yes)
	testing.expect_value(t, loki.int_le(&m, x, max(int)), yes)
	testing.expect_value(t, loki.int_le(&m, x, -1), loki.lit_not(yes))

	// one always-true variable, however often it's asked for, and two bound literals
	testing.expect_value(t, m.formula.num_vars, 3)
	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, loki.lit_is_true(yes, solution))

	// The solver may set yes true by luck, so also ask for it to be false.
	loki.add_clause(&m, loki.lit_not(yes))
	again, solution2 := loki.model_solve(&m)
	defer delete(solution2)
	testing.expect_value(t, again, loki.Result.Unsat)
}

// formula_satisfied reads x as the largest value whose bound literal is true,
// and rejects bound literals that disagree with each other.
@(private = "file")
read_value :: proc(
	m: ^loki.Model,
	x: loki.Int_Var,
	values: []int,
	lits: []loki.Literal,
	asg: []bool,
) -> (
	value: int,
	ordered: bool,
) {
	value, ordered = values[0], true
	for l, j in lits {
		if asg[loki.lit_var(l)] {
			value = values[j + 1]
		}
	}
	for l, j in lits {
		if !asg[loki.lit_var(l)] && values[j + 1] <= value {
			ordered = false
		}
	}
	return value, ordered
}

// [x == v] for every v, holes and both ends included, checked on every
// assignment: the clauses hold exactly when e is (x == v) and the bound
// literals agree. A v outside x's values gives the always-false literal.
@(test)
int_eq_is_true_exactly_at_its_value :: proc(t: ^testing.T) {
	domain := []int{0, 2, 3, 4, 5, 9}
	for v in -1 ..= 10 {
		m: loki.Model
		defer loki.model_destroy(&m)
		x := loki.new_int_var_from_values(&m, domain)
		e := loki.int_eq(&m, x, v)
		yes := loki.int_ge(&m, x, -1)
		if !slice.contains(domain, v) {
			testing.expectf(
				t,
				e == loki.lit_not(yes),
				"v=%d: want the always-false literal, got %v",
				v,
				e,
			)
			continue
		}
		lits := value_lits(&m, x, domain)
		defer delete(lits)
		asg := make([]bool, m.formula.num_vars)
		defer delete(asg)
		for mask in 0 ..< 1 << uint(m.formula.num_vars) {
			for i in 0 ..< len(asg) {
				asg[i] = mask & (1 << uint(i)) != 0
			}
			if !asg[loki.lit_var(yes)] {
				continue
			}
			value, ordered := read_value(&m, x, domain, lits, asg)
			want := ordered && asg[loki.lit_var(e)] == (value == v)
			if loki.formula_satisfied(m.formula, asg) != want {
				testing.expectf(
					t,
					false,
					"v=%d mask %b: formula %v, want %v",
					v,
					mask,
					!want,
					want,
				)
				break
			}
		}
	}
}

// A bound literal belongs to the variable, not to the rule it was made in: a
// rule that only made x and asked for its literals must never be blamed.
@(test)
int_bound_literals_ignore_rules :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	loki.begin_rule(&m, "make x")
	x := loki.new_int_var(&m, 0, 5)
	yes := loki.int_ge(&m, x, 0)
	loki.int_ge(&m, x, 3)
	loki.int_eq(&m, x, 4)
	loki.end_rule(&m)
	loki.begin_rule(&m, "x at least 3")
	loki.add_int_linear(&m, {x}, nil, .Ge, 3)
	loki.end_rule(&m)
	loki.begin_rule(&m, "x at most 1")
	loki.add_int_linear(&m, {x}, nil, .Le, 1)
	loki.end_rule(&m)

	for c in m.formula.clauses {
		testing.expectf(
			t,
			!slice.contains(c, loki.lit_not(m.rules[0].label)),
			"clause %v belongs to the rule",
			c,
		)
	}
	testing.expect_value(t, yes, loki.int_ge(&m, x, -1))

	result, solution, broken := loki.model_explain(&m)
	defer delete(solution)
	defer delete(broken)
	testing.expect_value(t, result, loki.Result.Unsat)
	slice.sort(broken)
	testing.expectf(
		t,
		slice.equal(broken, []string{"x at least 3", "x at most 1"}),
		"broken %v",
		broken,
	)
}

// 3x + 2y <= 12 with x in {0, 2..5, 9} and y in 1..4,
// is stored as it is: no literals, no lowering.
@(test)
int_linear_is_stored_as_written :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var_from_values(&m, {0, 2, 3, 4, 5, 9})
	y := loki.new_int_var(&m, 1, 4)
	loki.add_int_linear(&m, {y, x, y}, {1, 3, 1}, .Le, 12)

	testing.expect_value(t, m.formula.num_vars, 0)
	testing.expect_value(t, len(m.formula.linears), 0)
	if !testing.expect_value(t, len(m.formula.int_linears), 1) {
		return
	}
	c := m.formula.int_linears[0]
	testing.expect_value(t, c.k, 12)
	testing.expectf(t, slice.equal(c.vars, []loki.Int_Var{x, y}), "vars %v", c.vars) // repeats merged
	testing.expectf(t, slice.equal(c.coefs, []int{3, 2}), "coefs %v", c.coefs)

	// x + y <= 14 always holds: nothing is stored
	loki.add_int_linear(&m, {x, y}, nil, .Le, 13)
	testing.expect_value(t, len(m.formula.int_linears), 1)
}

// Random_Int_Model is a small random model, kept as plain numbers so the test
// can check it without loki.
@(private = "file")
Random_Int_Model :: struct {
	domains: [3][]int,
	n_vars:  int,
	cons:    [dynamic]Random_Int_Con,
}

@(private = "file")
Random_Int_Con :: struct {
	vars:     [4]int,
	coefs:    [4]int,
	n:        int,
	op:       loki.Linear_Op,
	k:        int,
	enforced: bool,
}

@(private = "file")
random_int_model :: proc() -> (r: Random_Int_Model) {
	r.n_vars = 1 + rand.int_max(3)
	for i in 0 ..< r.n_vars {
		vals: [dynamic]int
		for v in -3 ..= 5 {
			if rand.int_max(2) == 0 {
				append(&vals, v)
			}
		}
		if len(vals) == 0 {
			append(&vals, rand.int_max(9) - 3)
		}
		r.domains[i] = vals[:]
	}
	for _ in 0 ..< 1 + rand.int_max(3) {
		c := Random_Int_Con {
			n        = 1 + rand.int_max(4),
			op       = loki.Linear_Op(rand.int_max(3)),
			k        = rand.int_max(21) - 10,
			enforced = rand.int_max(3) == 0,
		}
		for j in 0 ..< c.n {
			c.vars[j] = rand.int_max(r.n_vars) // repeats allowed
			c.coefs[j] = rand.int_max(7) - 3
		}
		append(&r.cons, c)
	}
	return r
}

@(private = "file")
random_int_model_destroy :: proc(r: ^Random_Int_Model) {
	for i in 0 ..< r.n_vars {
		delete(r.domains[i])
	}
	delete(r.cons)
}

// con_holds evaluates c on integer values, with the enforcement literal e.
@(private = "file")
con_holds :: proc(c: Random_Int_Con, values: []int, e: bool) -> bool {
	if c.enforced && !e {
		return true
	}
	sum := 0
	for j in 0 ..< c.n {
		sum += c.coefs[j] * values[c.vars[j]]
	}
	switch c.op {
	case .Le:
		return sum <= c.k
	case .Ge:
		return sum >= c.k
	case .Eq:
		return sum == c.k
	}
	return false
}

// build makes r in m and returns its integer variables and enforcement literal.
@(private = "file")
build :: proc(m: ^loki.Model, r: Random_Int_Model) -> (xs: [3]loki.Int_Var, e: loki.Literal) {
	for i in 0 ..< r.n_vars {
		xs[i] = loki.new_int_var_from_values(m, r.domains[i])
	}
	e = loki.new_bool_var(m)
	for &c in r.cons {
		vars: [4]loki.Int_Var
		for j in 0 ..< c.n {
			vars[j] = xs[c.vars[j]]
		}
		enf := []loki.Literal{e}
		loki.add_int_linear(m, vars[:c.n], c.coefs[:c.n], c.op, c.k, enf if c.enforced else nil)
	}
	return xs, e
}

// The solver agrees with a count of the integer assignments, and its solution
// satisfies every constraint (it solves first, so its bound literals are made
// during the search). Then, with a bound literal for every value, the formula
// holds on exactly the assignments where every constraint does.
@(test)
int_linear_brute_force :: proc(t: ^testing.T) {
	rand.reset(15)
	for round in 0 ..< 1500 {
		r := random_int_model()
		defer random_int_model_destroy(&r)
		m: loki.Model
		defer loki.model_destroy(&m)
		xs, e := build(&m, r)

		feasible := count_feasible(r)
		result, solution := loki.model_solve(&m)
		defer delete(solution)
		if !testing.expectf(
			t,
			result == (loki.Result.Sat if feasible > 0 else loki.Result.Unsat),
			"round %d: %v, %d feasible",
			round,
			result,
			feasible,
		) {
			return
		}
		values: [3]int
		if result == .Sat {
			for i in 0 ..< r.n_vars {
				values[i] = loki.int_value(&m, xs[i], solution)
				testing.expect(t, slice.contains(r.domains[i], values[i]))
			}
			ev := loki.lit_is_true(e, solution)
			for c in r.cons {
				testing.expectf(
					t,
					con_holds(c, values[:r.n_vars], ev),
					"round %d: solution breaks %v",
					round,
					c,
				)
			}
			testing.expect(t, loki.formula_satisfied(m.formula, solution))
		}

		lits: [3][]loki.Literal
		for i in 0 ..< r.n_vars {
			lits[i] = value_lits(&m, xs[i], r.domains[i])
		}
		defer for i in 0 ..< r.n_vars {
			delete(lits[i])
		}
		asg := make([]bool, m.formula.num_vars)
		defer delete(asg)
		idx: [3]int
		for {
			for i in 0 ..< r.n_vars {
				values[i] = r.domains[i][idx[i]]
			}
			for ev in 0 ..= 1 {
				slice.fill(asg, false)
				for i in 0 ..< r.n_vars {
					for l, j in lits[i] {
						asg[loki.lit_var(l)] = j < idx[i]
					}
				}
				if tl, ok := m.true_lit.?; ok {
					asg[loki.lit_var(tl)] = true
				}
				asg[loki.lit_var(e)] = ev == 1
				want := true
				for c in r.cons {
					want &&= con_holds(c, values[:r.n_vars], ev == 1)
				}
				got := loki.formula_satisfied(m.formula, asg)
				if got != want {
					testing.expectf(
						t,
						false,
						"round %d values %v e %d: formula %v, want %v",
						round,
						values[:r.n_vars],
						ev,
						got,
						want,
					)
					return
				}
			}
			if !odometer(idx[:r.n_vars], r.domains[:r.n_vars]) {
				break
			}
		}
	}
}

// odometer moves idx to the next assignment, and reports false after the last.
@(private = "file")
odometer :: proc(idx: []int, domains: [][]int) -> bool {
	for i in 0 ..< len(idx) {
		idx[i] += 1
		if idx[i] < len(domains[i]) {
			return true
		}
		idx[i] = 0
	}
	return false
}

// count_feasible counts the assignments of r's integers and e that satisfy it.
@(private = "file")
count_feasible :: proc(r: Random_Int_Model) -> int {
	domains := r.domains
	idx: [3]int
	values: [3]int
	feasible := 0
	for {
		for i in 0 ..< r.n_vars {
			values[i] = r.domains[i][idx[i]]
		}
		for ev in 0 ..= 1 {
			ok := true
			for c in r.cons {
				ok &&= con_holds(c, values[:r.n_vars], ev == 1)
			}
			if ok {
				feasible += 1
			}
		}
		if !odometer(idx[:r.n_vars], domains[:r.n_vars]) {
			return feasible
		}
	}
}

// Bigger domains (up to 40 values, with holes) and up to four constraints, so
// the search makes bound literals and learns from integer explanations, all
// checked by LOKI_CHECK. Sat or Unsat must agree with a count.
@(test)
int_linear_brute_force_wide :: proc(t: ^testing.T) {
	rand.reset(71)
	for round in 0 ..< 300 {
		r: Random_Int_Model
		r.n_vars = 2 + rand.int_max(2)
		for i in 0 ..< r.n_vars {
			vals: [dynamic]int
			for v in -20 ..= 20 {
				if rand.int_max(4) != 0 {
					append(&vals, v)
				}
			}
			if len(vals) == 0 {
				append(&vals, 0)
			}
			r.domains[i] = vals[:]
		}
		for _ in 0 ..< 2 + rand.int_max(3) {
			c := Random_Int_Con {
				n        = 2 + rand.int_max(3),
				op       = loki.Linear_Op(rand.int_max(3)),
				k        = rand.int_max(61) - 30,
				enforced = rand.int_max(4) == 0,
			}
			for j in 0 ..< c.n {
				c.vars[j] = rand.int_max(r.n_vars)
				c.coefs[j] = rand.int_max(15) - 7
			}
			append(&r.cons, c)
		}
		defer random_int_model_destroy(&r)

		m: loki.Model
		defer loki.model_destroy(&m)
		xs, e := build(&m, r)
		feasible := count_feasible(r)
		result, solution := loki.model_solve(&m)
		defer delete(solution)
		if !testing.expectf(
			t,
			result == (loki.Result.Sat if feasible > 0 else loki.Result.Unsat),
			"round %d: %v, %d feasible",
			round,
			result,
			feasible,
		) {
			return
		}
		if result == .Sat {
			values: [3]int
			for i in 0 ..< r.n_vars {
				values[i] = loki.int_value(&m, xs[i], solution)
			}
			ev := loki.lit_is_true(e, solution)
			for c in r.cons {
				testing.expectf(
					t,
					con_holds(c, values[:r.n_vars], ev),
					"round %d: solution breaks %v",
					round,
					c,
				)
			}
		}
	}
}

// Order-breaking assignments ([x >= 3] true, [x >= 2] false) never satisfy the model.
@(test)
int_chain_forbids_gaps :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 4)
	ge := value_lits(&m, x, {0, 1, 2, 3, 4})
	defer delete(ge)
	asg := make([]bool, m.formula.num_vars)
	defer delete(asg)
	for mask in 0 ..< 1 << 4 {
		ordered := true
		for j in 0 ..< 4 {
			asg[loki.lit_var(ge[j])] = mask & (1 << uint(j)) != 0
			if j > 0 && asg[loki.lit_var(ge[j])] && !asg[loki.lit_var(ge[j - 1])] {
				ordered = false
			}
		}
		testing.expectf(t, loki.formula_satisfied(m.formula, asg) == ordered, "mask %b", mask)
	}
}

INT_RANGE_PANIC :: "loki: add_int_linear: numbers too large: see SUM_LIMIT"

// expect_int_range_panic builds x and y in 0..1 and z in SUM_LIMIT-1..SUM_LIMIT
// with the untracked heap allocator: the panic skips model_destroy, and that
// leak would be the test's, not loki's. add_int_linear then runs under the
// test's tracking allocator again, so if it allocated anything before
// panicking, the test would report a leak.
@(private = "file")
expect_int_range_panic :: proc(t: ^testing.T) -> (m: ^loki.Model, x, y, z: loki.Int_Var) {
	tracking := context.allocator
	context.allocator = runtime.heap_allocator()
	m = new(loki.Model)
	x = loki.new_int_var(m, 0, 1)
	y = loki.new_int_var(m, 0, 1)
	z = loki.new_int_var(m, loki.SUM_LIMIT - 1, loki.SUM_LIMIT)
	context.allocator = tracking
	testing.expect_assert_message(t, INT_RANGE_PANIC)
	return m, x, y, z
}

// Each case needs its own test: the panic ends the test.
@(test)
int_linear_refuses_huge_weights :: proc(t: ^testing.T) {
	m, x, y, _ := expect_int_range_panic(t)
	loki.add_int_linear(m, {x, y}, {1, max(int) - 1}, .Le, 0)
}

@(test)
int_linear_refuses_min_int_coefs :: proc(t: ^testing.T) {
	m, x, _, _ := expect_int_range_panic(t)
	loki.add_int_linear(m, {x}, {min(int)}, .Le, 0) // i128: abs works
}

@(test)
int_linear_refuses_min_int_k :: proc(t: ^testing.T) {
	m, x, _, _ := expect_int_range_panic(t)
	loki.add_int_linear(m, {x}, nil, .Le, min(int))
}

// z + z has constant part 2 * (SUM_LIMIT - 1). k cancels it, but the
// propagator's sums would pass SUM_LIMIT on the way.
@(test)
int_linear_refuses_constants_past_the_limit :: proc(t: ^testing.T) {
	m, _, _, z := expect_int_range_panic(t)
	loki.add_int_linear(m, {z, z}, nil, .Le, 2 * (loki.SUM_LIMIT - 1))
}

// The largest sum that fits: the weights and k add up to exactly SUM_LIMIT.
@(test)
int_linear_accepts_sums_up_to_the_limit :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 1)
	y := loki.new_int_var(&m, -1, 0)
	// weights (SUM_LIMIT - 5) + 2, constant 2 * -1, lowered k 1 - -2 = 3: SUM_LIMIT in all
	loki.add_int_linear(&m, {x, y}, {loki.SUM_LIMIT - 5, 2}, .Ge, 1)
	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, loki.int_value(&m, x, solution), 1)
}

@(test)
int_var_refuses_empty_domains :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	testing.expect_assert_message(t, "loki: new_int_var: empty domain")
	loki.new_int_var(&m, 5, 4)
}

@(test)
int_var_refuses_empty_value_lists :: proc(t: ^testing.T) {
	m: loki.Model
	testing.expect_assert_message(t, "loki: new_int_var: empty domain")
	loki.new_int_var_from_values(&m, {})
}

// A domain of a trillion values costs nothing: no literal per value, in the
// model or in the solver. x + y = 10^12 - 7 and x - y >= 10^11 need a handful.
@(test)
int_var_with_a_huge_domain_is_cheap :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	T :: 1_000_000_000_000
	x := loki.new_int_var(&m, 0, T)
	y := loki.new_int_var(&m, 0, T)
	loki.add_int_linear(&m, {x, y}, nil, .Eq, T - 7)
	loki.add_int_linear(&m, {x, y}, {1, -1}, .Ge, T / 10)

	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	vx, vy := loki.int_value(&m, x, solution), loki.int_value(&m, y, solution)
	testing.expectf(t, vx + vy == T - 7 && vx - vy >= T / 10, "x %d, y %d", vx, vy)
	testing.expectf(t, m.formula.num_vars <= 4, "%d Boolean variables", m.formula.num_vars)
}

// Literals made after a solve, and solving again: the bound literal the model
// asks for between solves must agree with what the solver knows.
@(test)
int_literals_between_solves :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 100)
	loki.add_int_linear(&m, {x}, nil, .Ge, 40)
	r1, s1 := loki.model_solve(&m)
	defer delete(s1)
	testing.expect_value(t, r1, loki.Result.Sat)
	testing.expect_value(t, loki.int_value(&m, x, s1), 40)

	loki.add_clause(&m, loki.int_ge(&m, x, 70))
	loki.add_clause(&m, loki.int_le(&m, x, 75))
	r2, s2 := loki.model_solve(&m)
	defer delete(s2)
	testing.expect_value(t, r2, loki.Result.Sat)
	testing.expect_value(t, loki.int_value(&m, x, s2), 70)
	testing.expect_value(t, loki.int_value(&m, x, s1), 40) // an older solution still reads the same

	loki.add_clause(&m, loki.int_le(&m, x, 69))
	r3, s3 := loki.model_solve(&m)
	defer delete(s3)
	testing.expect_value(t, r3, loki.Result.Unsat)
}

// The values are checked before anything is allocated, so a panic leaks nothing.
@(test)
int_var_refuses_values_past_the_limit :: proc(t: ^testing.T) {
	m: loki.Model
	testing.expect_assert_message(t, "loki: new_int_var: value too large: see SUM_LIMIT")
	loki.new_int_var_from_values(&m, {0, loki.SUM_LIMIT + 1})
}

@(test)
int_var_refuses_ranges_past_the_limit :: proc(t: ^testing.T) {
	m: loki.Model
	testing.expect_assert_message(t, "loki: new_int_var: value too large: see SUM_LIMIT")
	loki.new_int_var(&m, -loki.SUM_LIMIT - 1, 0)
}

// Bound literals of a constraint's own integers as its enforcement and as its
// Boolean terms ("if x >= 5 then x + y <= 3", and goals over both x and
// [x >= v]): every explanation is checked by LOKI_CHECK, and the answer must
// agree with a count.
@(test)
int_linear_on_its_own_bound_literals :: proc(t: ^testing.T) {
	rand.reset(5)
	for round in 0 ..< 400 {
		m: loki.Model
		defer loki.model_destroy(&m)
		x := loki.new_int_var(&m, 0, 9)
		y := loki.new_int_var(&m, 0, 9)
		vx, vy := rand.int_max(10), rand.int_max(10)
		ex := loki.int_ge(&m, x, vx)
		ey := loki.int_le(&m, y, vy)
		a, b, k := rand.int_max(7) - 3, rand.int_max(7) - 3, rand.int_max(21) - 10
		w := rand.int_max(9) - 4
		op := loki.Linear_Op(rand.int_max(3))
		loki.add_int_linear(&m, {x, y}, {a, b}, op, k, {ex})
		// w * [y <= vy] + x - y >= k2, without enforcement, through the goal's path
		k2 := rand.int_max(11) - 5
		loki.add_int_linear(&m, {x, y}, {1, -1}, .Ge, k2 - 9, {ey})

		feasible := false
		best := 0
		for xv in 0 ..= 9 {
			for yv in 0 ..= 9 {
				s1 := a * xv + b * yv
				ok1 :=
					xv < vx ||
					(op == .Le && s1 <= k || op == .Ge && s1 >= k || op == .Eq && s1 == k)
				ok2 := yv > vy || xv - yv >= k2 - 9
				if ok1 && ok2 {
					cost := (w if yv <= vy else 0) + xv - yv
					if !feasible || cost < best {
						best = cost
					}
					feasible = true
				}
			}
		}

		result, cost, solution := loki.model_minimize(
			&m,
			{lits = {ey}, weights = {w}, vars = {x, y}, coefs = {1, -1}},
		)
		defer delete(solution)
		if !testing.expectf(
			t,
			result == (loki.Result.Sat if feasible else loki.Result.Unsat),
			"round %d: %v",
			round,
			result,
		) {
			return
		}
		if feasible {
			testing.expectf(t, cost == best, "round %d: cost %d, want %d", round, cost, best)
		}
	}
}
