package tests

import loki ".."
import "core:testing"


// Largest independent set of the Petersen graph: no edge has both ends in it.
@(test)
max_independent_set :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	in_set := make([]loki.Literal, 10)
	defer delete(in_set)
	for &v in in_set {
		v = loki.new_bool_var(&m)
	}
	for e in PETERSEN {
		loki.add_clause(&m, loki.lit_not(in_set[e[0]]), loki.lit_not(in_set[e[1]]))
	}

	result, value, solution := loki.model_maximize(&m, {lits = in_set})
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, value, 4)
	for e in PETERSEN {
		both :=
			loki.lit_is_true(in_set[e[0]], solution) && loki.lit_is_true(in_set[e[1]], solution)
		testing.expectf(t, !both, "edge %v has both ends in the set", e)
	}
}

// Random small models with random weights, some negative, against brute force.
@(test)
minimize_matches_brute_force :: proc(t: ^testing.T) {
	NUM_VARS :: 6
	rng := u64(0xD1B54A32D192ED03)
	next :: proc(state: ^u64, n: int) -> int {
		state^ ~= state^ << 13
		state^ ~= state^ >> 7
		state^ ~= state^ << 17
		return int(state^ % u64(n))
	}

	for case_i in 0 ..< 200 {
		m: loki.Model
		defer loki.model_destroy(&m)
		vars: [NUM_VARS]loki.Literal
		for &v in vars {
			v = loki.new_bool_var(&m)
		}

		// clauses as DIMACS-style ints, kept for the brute force
		clauses := make([dynamic][]int)
		defer {
			for c in clauses {
				delete(c)
			}
			delete(clauses)
		}
		for _ in 0 ..< next(&rng, 10) {
			c := make([]int, 1 + next(&rng, 3))
			lits := make([]loki.Literal, len(c))
			defer delete(lits)
			for &x, k in c {
				v := next(&rng, NUM_VARS)
				neg := next(&rng, 2) == 0
				x = -(v + 1) if neg else v + 1
				lits[k] = loki.lit_not(vars[v]) if neg else vars[v]
			}
			append(&clauses, c)
			loki.add_clause(&m, ..lits)
		}
		weights: [NUM_VARS]int
		for &w in weights {
			w = next(&rng, 7) - 3 // -3 ..= 3
		}

		result, cost, solution := loki.model_minimize(&m, {lits = vars[:], weights = weights[:]})
		defer delete(solution)

		// brute force: the cheapest assignment that satisfies every clause
		best, found := 0, false
		outer: for bits in 0 ..< 1 << NUM_VARS {
			for c in clauses {
				ok := false
				for x in c {
					on := bits & (1 << uint(abs(x) - 1)) != 0
					ok ||= on if x > 0 else !on
				}
				if !ok {
					continue outer
				}
			}
			total := 0
			for w, v in weights {
				if bits & (1 << uint(v)) != 0 {
					total += w
				}
			}
			if !found || total < best {
				best, found = total, true
			}
		}

		if !found {
			testing.expectf(t, result == .Unsat, "case %d: got %v, want Unsat", case_i, result)
			continue
		}
		if !testing.expectf(t, result == .Sat, "case %d: got %v, want Sat", case_i, result) {
			continue
		}
		testing.expectf(t, cost == best, "case %d: cost %d, brute force %d", case_i, cost, best)

		// the solution has that cost, and satisfies every clause
		total := 0
		for w, v in weights {
			if loki.lit_is_true(vars[v], solution) {
				total += w
			}
		}
		testing.expectf(
			t,
			total == cost,
			"case %d: solution costs %d, cost says %d",
			case_i,
			total,
			cost,
		)
		for c in clauses {
			ok := false
			for x in c {
				l := vars[abs(x) - 1]
				ok ||= loki.lit_is_true(l if x > 0 else loki.lit_not(l), solution)
			}
			testing.expectf(t, ok, "case %d: solution breaks clause %v", case_i, c)
		}
	}
}

// Weights loki can't add up safely are refused, before anything is solved.
// Each case needs its own test: the panic ends the test. Only min(int) is used
// here: without the guard it fails at once (wrong cost), where any other huge
// weight would make the optimizer build that many copies and never finish.
// sum_fits_test.odin checks the limit itself.
OVERFLOW_PANIC :: "loki: objective weights too large: see SUM_LIMIT"

@(test)
minimize_refuses_min_int :: proc(t: ^testing.T) {
	// -min(int) overflows; this used to return cost min(int) with x false
	m: loki.Model
	x := loki.new_bool_var(&m)
	testing.expect_assert_message(t, OVERFLOW_PANIC)
	_, _, _ = loki.model_minimize(&m, {lits = {x}, weights = {min(int)}})
}

@(test)
maximize_refuses_min_int :: proc(t: ^testing.T) {
	m: loki.Model
	x := loki.new_bool_var(&m)
	testing.expect_assert_message(t, OVERFLOW_PANIC)
	_, _, _ = loki.model_maximize(&m, {lits = {x}, weights = {min(int)}})
}
