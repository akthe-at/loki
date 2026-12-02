package tests

import loki ".."
import "core:math/rand"
import "core:slice"
import "core:testing"

// Written is a random constraint as the caller wrote it, before add_linear
// normalizes it.
@(private = "file")
Written :: struct {
	lits:        [dynamic]loki.Literal,
	weights:     [dynamic]int,
	op:          loki.Linear_Op,
	k:           int,
	enforcement: [dynamic]loki.Literal,
}

@(private = "file")
written_holds :: proc(c: Written, assignment: []bool) -> bool {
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

@(private = "file")
any_lit :: proc(n: int) -> loki.Literal {
	l := loki.lit_pos(loki.Var(rand.int_max(n)))
	return loki.lit_not(l) if rand.int_max(2) == 0 else l
}

// Random_Model is a small random model, and the same constraints kept as
// written, so a brute force can check the solver.
@(private = "file")
Random_Model :: struct {
	m:       loki.Model,
	n:       int,
	clauses: [dynamic][dynamic]loki.Literal,
	written: [dynamic]Written,
}

@(private = "file")
random_model :: proc(r: ^Random_Model, n: int) {
	r.n = n
	for _ in 0 ..< n {
		_ = loki.new_bool_var(&r.m)
	}
	for _ in 0 ..< rand.int_max(n + 1) {
		c: [dynamic]loki.Literal
		for _ in 0 ..< 1 + rand.int_max(3) {
			append(&c, any_lit(n))
		}
		loki.add_clause(&r.m, ..c[:])
		append(&r.clauses, c)
	}
	for _ in 0 ..< 1 + rand.int_max(3) {
		w: Written
		for _ in 0 ..< 1 + rand.int_max(6) {
			append(&w.lits, any_lit(n))
			append(&w.weights, rand.int_max(9) - 3)
		}
		w.op = loki.Linear_Op(rand.int_max(3))
		w.k = rand.int_max(12) - 2
		if rand.int_max(3) == 0 {
			for _ in 0 ..< 1 + rand.int_max(2) {
				append(&w.enforcement, any_lit(n))
			}
		}
		loki.add_linear(&r.m, w.lits[:], w.weights[:], w.op, w.k, w.enforcement[:])
		append(&r.written, w)
	}
}

@(private = "file")
random_model_destroy :: proc(r: ^Random_Model) {
	loki.model_destroy(&r.m)
	for c in r.clauses {
		delete(c)
	}
	delete(r.clauses)
	for w in r.written {
		delete(w.lits)
		delete(w.weights)
		delete(w.enforcement)
	}
	delete(r.written)
}

// holds checks a full assignment against everything as written.
@(private = "file")
holds :: proc(r: Random_Model, assignment: []bool) -> bool {
	for c in r.clauses {
		if !loki.clause_satisfied(c[:], assignment) {
			return false
		}
	}
	for w in r.written {
		if !written_holds(w, assignment) {
			return false
		}
	}
	return true
}

// brute_force reports whether some assignment that makes every literal of
// assumed true satisfies r.
@(private = "file")
brute_force :: proc(r: Random_Model, assumed: []loki.Literal) -> bool {
	a := make([]bool, r.n)
	defer delete(a)
	next: for mask in 0 ..< 1 << uint(r.n) {
		for v in 0 ..< r.n {
			a[v] = mask & (1 << uint(v)) != 0
		}
		for l in assumed {
			if !loki.lit_is_true(l, a) {
				continue next
			}
		}
		if holds(r, a) {
			return true
		}
	}
	return false
}

// 3,000 small random models, clauses plus linears with every op, negative
// weights and, a third of the time, enforcement literals: model_solve agrees
// with a brute force, and every Sat answer holds.
@(test)
linear_solve_matches_brute_force :: proc(t: ^testing.T) {
	rand.reset(7)
	sat, unsat := 0, 0
	for round in 0 ..< 3000 {
		r: Random_Model
		defer random_model_destroy(&r)
		random_model(&r, 1 + rand.int_max(8))

		result, solution := loki.model_solve(&r.m)
		defer delete(solution)
		want := loki.Result.Sat if brute_force(r, nil) else loki.Result.Unsat
		if !testing.expectf(t, result == want, "round %d: got %v, want %v", round, result, want) {
			return
		}
		if result == .Sat {
			sat += 1
			testing.expectf(
				t,
				holds(r, solution),
				"round %d: the answer breaks a constraint",
				round,
			)
		} else {
			unsat += 1
		}
	}
	testing.expectf(t, sat > 500 && unsat > 500, "only %d Sat and %d Unsat", sat, unsat)
}

// One solver, many solves under different assumptions: the slacks must come
// back right after every backtrack and every solve.
@(test)
linear_solver_reuse :: proc(t: ^testing.T) {
	rand.reset(13)
	for round in 0 ..< 300 {
		r: Random_Model
		defer random_model_destroy(&r)
		random_model(&r, 4 + rand.int_max(5))

		s := loki.solver_make(&r.m.formula)
		defer loki.solver_destroy(&s)
		for try in 0 ..< 10 {
			assumed: [dynamic]loki.Literal
			defer delete(assumed)
			for _ in 0 ..< rand.int_max(4) {
				append(&assumed, any_lit(r.n))
			}
			result := loki.solve_with_assumptions(&s, assumed[:])
			want := loki.Result.Sat if brute_force(r, assumed[:]) else loki.Result.Unsat
			if !testing.expectf(
				t,
				result == want,
				"round %d try %d: got %v, want %v",
				round,
				try,
				result,
				want,
			) {
				return
			}
			if result == .Sat {
				a := make([]bool, r.n)
				defer delete(a)
				for v in 0 ..< r.n {
					a[v] = s.values[v] == .True
				}
				testing.expectf(
					t,
					holds(r, a),
					"round %d try %d: the answer breaks a constraint",
					round,
					try,
				)
			}
		}
	}
}

// 150 random 3-SAT models with 6 weighted sums each, 40 variables, so there are
// real conflicts and restarts: native linears and a counter (each
// weight as that many copies) give the same answers, and the counter's model
// accepts the native answer.
@(test)
linear_solve_matches_the_counter :: proc(t: ^testing.T) {
	rand.reset(11)
	sat, unsat := 0, 0
	for round in 0 ..< 150 {
		n :: 40
		native, counter: loki.Model
		defer loki.model_destroy(&native)
		defer loki.model_destroy(&counter)
		for _ in 0 ..< n {
			_ = loki.new_bool_var(&native)
			_ = loki.new_bool_var(&counter)
		}
		for _ in 0 ..< 120 + rand.int_max(60) {
			c: [3]loki.Literal
			for &l in c {
				l = any_lit(n)
			}
			loki.add_clause(&native, ..c[:])
			loki.add_clause(&counter, ..c[:])
		}
		for _ in 0 ..< 6 {
			lits: [dynamic]loki.Literal
			weights: [dynamic]int
			copies: [dynamic]loki.Literal
			defer {
				delete(lits)
				delete(weights)
				delete(copies)
			}
			total := 0
			for _ in 0 ..< 8 + rand.int_max(10) {
				l := any_lit(n)
				w := 1 + rand.int_max(4)
				append(&lits, l)
				append(&weights, w)
				for _ in 0 ..< w {
					append(&copies, l)
				}
				total += w
			}
			k := rand.int_max(total)
			if rand.int_max(2) == 0 {
				loki.add_linear(&native, lits[:], weights[:], .Le, k)
				loki.add_at_most(&counter, copies[:], k)
			} else {
				loki.add_linear(&native, lits[:], weights[:], .Ge, k)
				loki.add_at_least(&counter, copies[:], k)
			}
		}

		r1, s1 := loki.model_solve(&native)
		defer delete(s1)
		r2, s2 := loki.model_solve(&counter)
		defer delete(s2)
		if !testing.expectf(t, r1 == r2, "round %d: native %v, counter %v", round, r1, r2) {
			return
		}
		if r1 == .Unsat {
			unsat += 1
			continue
		}
		sat += 1
		testing.expectf(
			t,
			loki.formula_satisfied(native.formula, s1),
			"round %d: native answer breaks its model",
			round,
		)
		// The counter's model has extra variables. Fix the 40 real ones to the
		// native answer and ask whether the counter can fill in the rest.
		s := loki.solver_make(&counter.formula)
		defer loki.solver_destroy(&s)
		fixed: [n]loki.Literal
		for v in 0 ..< n {
			l := loki.lit_pos(loki.Var(v))
			fixed[v] = l if s1[v] else loki.lit_not(l)
		}
		testing.expectf(
			t,
			loki.solve_with_assumptions(&s, fixed[:]) == .Sat,
			"round %d: the counter rejects the native answer",
			round,
		)
	}
	testing.expectf(t, sat > 30 && unsat > 30, "only %d Sat and %d Unsat", sat, unsat)
}

// a can never reach 2 on its own: the solver sees k < 0 and stops at the root.
@(test)
linear_impossible_is_unsat :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	loki.add_linear(&m, {a}, nil, .Ge, 2)
	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Unsat)
}

// a - a <= -1 cancels to 0 <= -1: no terms left, and still impossible. With no
// terms to loop over, the check for k < 0 has to happen outside the terms loop.
@(test)
linear_impossible_without_terms_is_unsat :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	loki.add_linear(&m, {a, a}, {1, -1}, .Le, -1)
	testing.expect_value(t, len(m.formula.linears[0].lits), 0)
	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Unsat)
}

// 5·a + 1·b <= 3: a's term alone is over 3, so a is false from the start, and
// a clause that wants a makes the model Unsat.
@(test)
linear_heavy_term_is_false_at_the_root :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	loki.add_linear(&m, {a, b}, {5, 1}, .Le, 3)

	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, !solution[0])

	loki.add_clause(&m, a)
	result2, solution2 := loki.model_solve(&m)
	defer delete(solution2)
	testing.expect_value(t, result2, loki.Result.Unsat)
}

// With a and b assumed, 2·a + 2·b + 1·c <= 3 has no room. The linear's
// explanation is how analyze_final finds which assumptions to blame: both, and
// not the unrelated d.
@(test)
linear_explains_failed_assumptions :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	c := loki.new_bool_var(&m)
	d := loki.new_bool_var(&m)
	loki.add_linear(&m, {a, b, c}, {2, 2, 1}, .Le, 3)

	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	testing.expect_value(t, loki.solve_with_assumptions(&s, {d, a, b}), loki.Result.Unsat)
	testing.expect_value(t, len(s.failed_assumptions), 2)
	for l in s.failed_assumptions {
		testing.expect(t, l == a || l == b)
	}
	testing.expect_value(t, loki.solve_with_assumptions(&s, {d, a, c}), loki.Result.Sat)
}

// reduce_db deletes learned clauses and arena_compact moves the rest, fixing up
// every clause reason on the trail. A linear reason is not in the arena, so it
// must be left alone. Cleaning up after every few conflicts makes that happen
// many times, with linear reasons on the trail.
@(test)
linear_reasons_survive_clause_cleanup :: proc(t: ^testing.T) {
	rand.reset(17)
	reductions := 0
	for round in 0 ..< 200 {
		n :: 60
		m: loki.Model
		defer loki.model_destroy(&m)
		for _ in 0 ..< n {
			_ = loki.new_bool_var(&m)
		}
		for _ in 0 ..< 250 + rand.int_max(20) {
			c: [3]loki.Literal
			for &l in c {
				l = any_lit(n)
			}
			loki.add_clause(&m, ..c[:])
		}
		for _ in 0 ..< 6 {
			lits: [dynamic]loki.Literal
			weights: [dynamic]int
			defer {
				delete(lits)
				delete(weights)
			}
			total := 0
			for _ in 0 ..< 8 + rand.int_max(10) {
				append(&lits, any_lit(n))
				w := 1 + rand.int_max(4)
				append(&weights, w)
				total += w
			}
			loki.add_linear(
				&m,
				lits[:],
				weights[:],
				.Le if rand.int_max(2) == 0 else .Ge,
				rand.int_max(total),
			)
		}

		want, solution := loki.model_solve(&m)
		delete(solution)

		s := loki.solver_make(&m.formula)
		defer loki.solver_destroy(&s)
		s.reduce_first = 3
		s.reduce_inc = 1
		result := loki.solve(&s)
		reductions += s.reductions
		if !testing.expectf(t, result == want, "round %d: got %v, want %v", round, result, want) {
			return
		}
		if result == .Sat {
			a: [n]bool
			for v in 0 ..< n {
				a[v] = s.values[v] == .True
			}
			testing.expectf(
				t,
				loki.formula_satisfied(m.formula, a[:]),
				"round %d: the answer breaks a constraint",
				round,
			)
		}
	}
	testing.expectf(t, reductions > 200, "only %d clean-ups", reductions)
}

// Linears inside rules: the rule's label is one more enforcement literal, so
// model_explain can blame them. Monday needs two of three nurses, Alice and Bob
// are off, and Carol's Tuesday rule has nothing to do with it.
@(test)
linear_rules_are_explained :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	alice := loki.new_bool_var(&m)
	bob := loki.new_bool_var(&m)
	carol := loki.new_bool_var(&m)
	carol_tue := loki.new_bool_var(&m)

	loki.begin_rule(&m, "two on monday")
	loki.add_linear(&m, {alice, bob, carol}, nil, .Eq, 2)
	loki.end_rule(&m)
	loki.begin_rule(&m, "alice and bob off monday")
	loki.add_linear(&m, {alice, bob}, nil, .Le, 0)
	loki.end_rule(&m)
	loki.begin_rule(&m, "carol at most one day")
	loki.add_linear(&m, {carol, carol_tue}, nil, .Le, 1)
	loki.end_rule(&m)

	result, solution, broken := loki.model_explain(&m)
	defer delete(solution)
	defer delete(broken)
	testing.expect_value(t, result, loki.Result.Unsat)
	want := []string{"two on monday", "alice and bob off monday"}
	ok := len(broken) == len(want)
	for name in want {
		ok &&= slice.contains(broken, name)
	}
	testing.expectf(t, ok, "broken %v, want %v", broken, want)
}

// Plain SAT restarts geometrically; a problem with sums uses Luby, which keeps
// a stuck search from running for minutes. Either can be changed after
// solver_make.
@(test)
restart_default_depends_on_sums :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	loki.add_clause(&m, a, b)
	plain := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&plain)
	testing.expect_value(t, plain.restart_schedule, loki.Restart_Schedule.Geometric)

	loki.add_linear(&m, {a, b}, {2, 3}, .Le, 4)
	with_sums := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&with_sums)
	testing.expect_value(t, with_sums.restart_schedule, loki.Restart_Schedule.Luby)
}
