package tests

import loki ".."
import "core:math/rand"
import "core:slice"
import "core:testing"

// expect_linear checks the one constraint m holds, in its stored form.
@(private = "file")
expect_linear :: proc(
	t: ^testing.T,
	m: ^loki.Model,
	lits: []loki.Literal,
	weights: []int,
	k: int,
	loc := #caller_location,
) {
	if !testing.expect_value(t, len(m.formula.linears), 1, loc) {
		return
	}
	c := m.formula.linears[0]
	testing.expectf(t, slice.equal(c.lits, lits), "lits %v, want %v", c.lits, lits, loc = loc)
	testing.expectf(
		t,
		slice.equal(c.weights, weights),
		"weights %v, want %v",
		c.weights,
		weights,
		loc = loc,
	)
	testing.expect_value(t, c.k, k, loc)
}

@(test)
linear_normalizes_the_example :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	c := loki.new_bool_var(&m)

	// 2a + 3¬b - c + a <= 3  ->  3a + 3¬b + ¬c <= 4
	loki.add_linear(&m, {a, loki.lit_not(b), c, a}, {2, 3, -1, 1}, .Le, 3)
	expect_linear(t, &m, {a, loki.lit_not(b), loki.lit_not(c)}, {3, 3, 1}, 4)
}

@(test)
linear_at_least_becomes_at_most :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	c := loki.new_bool_var(&m)

	// at least 2 of a, b, c  ->  at most 1 of ¬a, ¬b, ¬c
	loki.add_linear(&m, {a, b, c}, nil, .Ge, 2)
	expect_linear(t, &m, {loki.lit_not(a), loki.lit_not(b), loki.lit_not(c)}, {1, 1, 1}, 1)
}

@(test)
linear_sorts_largest_first :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := [4]loki.Literal{}
	for &l in x {
		l = loki.new_bool_var(&m)
	}
	// equal weights keep variable order
	loki.add_linear(&m, {x[3], x[0], x[2], x[1]}, {2, 1, 5, 2}, .Le, 6)
	expect_linear(t, &m, {x[2], x[1], x[3], x[0]}, {5, 2, 2, 1}, 6)

	// long enough that the sort isn't a plain insertion sort: 40 terms,
	// weights 1, 2, 1, 2, ...; the 2s come first, then the 1s, each in variable order
	long_lits: [dynamic]loki.Literal
	long_weights: [dynamic]int
	defer delete(long_lits)
	defer delete(long_weights)
	for i in 0 ..< 40 {
		append(&long_lits, loki.new_bool_var(&m))
		append(&long_weights, 1 + i % 2)
	}
	loki.add_linear(&m, long_lits[:], long_weights[:], .Le, 10)
	if testing.expect_value(t, len(m.formula.linears), 2) {
		stored := m.formula.linears[1]
		for i in 0 ..< 20 {
			testing.expect_value(t, stored.lits[i], long_lits[2 * i + 1])
			testing.expect_value(t, stored.lits[20 + i], long_lits[2 * i])
		}
	}
}

@(test)
linear_drops_what_cannot_matter :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)

	// a + b <= 2 always holds: nothing stored
	loki.add_linear(&m, {a, b}, nil, .Le, 2)
	testing.expect_value(t, len(m.formula.linears), 0)

	// a + ¬a + b <= 1: a and ¬a cancel to the constant 1, leaving b <= 0
	loki.add_linear(&m, {a, loki.lit_not(a), b}, nil, .Le, 1)
	expect_linear(t, &m, {b}, {1}, 0)
}

@(test)
linear_impossible_is_kept :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)

	// a >= 2 can never hold: kept, with k < 0, for the solver to see
	loki.add_linear(&m, {a}, nil, .Ge, 2)
	expect_linear(t, &m, {loki.lit_not(a)}, {1}, -1)
}

@(test)
linear_exactly_is_two_constraints :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	c := loki.new_bool_var(&m)

	loki.add_linear(&m, {a, b, c}, nil, .Eq, 1)
	if testing.expect_value(t, len(m.formula.linears), 2) {
		testing.expect_value(t, m.formula.linears[0].k, 1)
		testing.expect_value(t, m.formula.linears[1].k, 2) // at most 2 of ¬a, ¬b, ¬c
	}
}

@(test)
linear_copies_and_enforces :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	e := loki.new_bool_var(&m)

	lits := [2]loki.Literal{a, b}
	weights := [2]int{1, 1}
	enf := [1]loki.Literal{e}
	loki.add_linear(&m, lits[:], weights[:], .Le, 1, enf[:])
	lits[0], weights[0], enf[0] = b, 7, a

	expect_linear(t, &m, {a, b}, {1, 1}, 1)
	if len(m.formula.linears) == 1 {
		testing.expect(t, slice.equal(m.formula.linears[0].enforcement, []loki.Literal{e}))
	}
}

@(test)
linear_inside_a_rule_gets_the_label :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	e := loki.new_bool_var(&m)

	label := loki.begin_rule(&m, "one of a and b")
	loki.add_linear(&m, {a, b}, nil, .Le, 1, {e})
	loki.end_rule(&m)
	loki.add_linear(&m, {a, b}, nil, .Le, 1)

	if testing.expect_value(t, len(m.formula.linears), 2) {
		testing.expect(t, slice.equal(m.formula.linears[0].enforcement, []loki.Literal{e, label}))
		testing.expect_value(t, len(m.formula.linears[1].enforcement), 0)
	}
}

// Numbers add_linear can't add up safely are refused before any arithmetic.
// Each case needs its own test: the panic ends the test.
LINEAR_OVERFLOW_PANIC :: "loki: add_linear: weights or k too large: see SUM_LIMIT"

@(test)
linear_refuses_min_int_k :: proc(t: ^testing.T) {
	// .Ge negates k, and -min(int) overflows
	m: loki.Model
	a := loki.new_bool_var(&m)
	testing.expect_assert_message(t, LINEAR_OVERFLOW_PANIC)
	loki.add_linear(&m, {a}, nil, .Ge, min(int))
}

@(test)
linear_refuses_a_sum_over_the_limit :: proc(t: ^testing.T) {
	m: loki.Model
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	testing.expect_assert_message(t, LINEAR_OVERFLOW_PANIC)
	loki.add_linear(&m, {a, b}, {loki.SUM_LIMIT - 1, 2}, .Le, 1)
}

// Linear_Case is a random constraint as the caller wrote it.
@(private = "file")
Linear_Case :: struct {
	lits:        [dynamic]loki.Literal,
	weights:     [dynamic]int,
	op:          loki.Linear_Op,
	k:           int,
	enforcement: [dynamic]loki.Literal,
}

// case_holds evaluates the constraint as written, without normalizing it.
@(private = "file")
case_holds :: proc(c: Linear_Case, assignment: []bool) -> bool {
	for e in c.enforcement {
		if !loki.lit_is_true(e, assignment) {
			return true
		}
	}
	sum := 0
	for l, i in c.lits {
		if loki.lit_is_true(l, assignment) {
			sum += c.weights[i]
		}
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

@(test)
linear_normalizing_keeps_the_meaning :: proc(t: ^testing.T) {
	rand.reset(29)
	for round in 0 ..< 2000 {
		n := 1 + rand.int_max(6)
		m: loki.Model
		defer loki.model_destroy(&m)
		for _ in 0 ..< n {
			_ = loki.new_bool_var(&m)
		}

		c: Linear_Case
		defer {
			delete(c.lits)
			delete(c.weights)
			delete(c.enforcement)
		}
		random_lit :: proc(n: int) -> loki.Literal {
			l := loki.lit_pos(loki.Var(rand.int_max(n)))
			return loki.lit_not(l) if rand.int_max(2) == 0 else l
		}
		for _ in 0 ..< rand.int_max(7) {
			append(&c.lits, random_lit(n))
			append(&c.weights, rand.int_max(11) - 4)
		}
		c.op = loki.Linear_Op(rand.int_max(3))
		c.k = rand.int_max(13) - 4
		for _ in 0 ..< rand.int_max(3) {
			append(&c.enforcement, random_lit(n))
		}
		loki.add_linear(&m, c.lits[:], c.weights[:], c.op, c.k, c.enforcement[:])

		for stored in m.formula.linears {
			for w, i in stored.weights {
				testing.expectf(t, w > 0, "round %d: weight %d", round, w)
				if i > 0 {
					testing.expectf(t, stored.weights[i - 1] >= w, "round %d: not sorted", round)
				}
				for l in stored.lits[:i] {
					testing.expectf(
						t,
						loki.lit_var(l) != loki.lit_var(stored.lits[i]),
						"round %d: variable twice",
						round,
					)
				}
			}
		}

		assignment := make([]bool, n)
		defer delete(assignment)
		for mask in 0 ..< 1 << uint(n) {
			for v in 0 ..< n {
				assignment[v] = mask & (1 << uint(v)) != 0
			}
			want := case_holds(c, assignment)
			got := loki.formula_satisfied(m.formula, assignment)
			if !testing.expectf(
				t,
				got == want,
				"round %d, mask %b: stored form says %v, original %v",
				round,
				mask,
				got,
				want,
			) {
				return
			}
		}
	}
}
