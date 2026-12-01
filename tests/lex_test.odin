package tests

import loki ".."
import "core:testing"

// Tests for Lesson 13 part 3, step 1: model_minimize_lex.

// (x ∨ y) and (x ∨ z). Goal "x off" wants x false, goal "y, z off" wants y and
// z false, and both can't have their way. The goal that comes first wins.
@(test)
lex_priority_decides :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_bool_var(&m)
	y := loki.new_bool_var(&m)
	z := loki.new_bool_var(&m)
	loki.add_clause(&m, x, y)
	loki.add_clause(&m, x, z)

	x_off := []loki.Literal{x}
	yz_off := []loki.Literal{y, z}

	{
		// x first: x stays false, so y and z are both true
		goals := []loki.Goal{{lits = x_off}, {lits = yz_off}}
		result, costs, solution := loki.model_minimize_lex(&m, goals)
		defer delete(costs)
		defer delete(solution)
		testing.expect_value(t, result, loki.Result.Sat)
		testing.expectf(t, costs[0] == 0 && costs[1] == 2, "x first: costs %v, want [0, 2]", costs)
		testing.expect(t, !loki.lit_is_true(x, solution))
	}
	{
		// y and z first: x is true, so y and z can both be false
		goals := []loki.Goal{{lits = yz_off}, {lits = x_off}}
		result, costs, solution := loki.model_minimize_lex(&m, goals)
		defer delete(costs)
		defer delete(solution)
		testing.expect_value(t, result, loki.Result.Sat)
		testing.expectf(
			t,
			costs[0] == 0 && costs[1] == 1,
			"y, z first: costs %v, want [0, 1]",
			costs,
		)
		testing.expect(t, loki.lit_is_true(x, solution))
	}
}

@(test)
lex_unsat_model :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_bool_var(&m)
	loki.add_clause(&m, x)
	loki.add_clause(&m, loki.lit_not(x))

	goals := []loki.Goal{{lits = {x}}}
	result, costs, solution := loki.model_minimize_lex(&m, goals)
	testing.expect_value(t, result, loki.Result.Unsat)
	testing.expect(
		t,
		costs == nil && solution == nil,
		"an Unsat model has no costs and no solution",
	)
}

// Random small models with two or three weighted goals, against brute force:
// the costs must be the smallest in priority order, and the solution must
// satisfy every clause and have those costs.
@(test)
lex_matches_brute_force :: proc(t: ^testing.T) {
	NUM_VARS :: 6
	rng := u64(0x2545F4914F6CDD1D)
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
			for &x in c {
				v := next(&rng, NUM_VARS) + 1
				x = v if next(&rng, 2) == 0 else -v
			}
			append(&clauses, c)
			lits := make([]loki.Literal, len(c))
			defer delete(lits)
			for x, i in c {
				lits[i] = loki.lit_from_dimacs(x)
			}
			loki.add_clause(&m, ..lits)
		}

		// each goal: every variable with a weight in -3..3
		num_goals := 2 + next(&rng, 2)
		weights := make([][NUM_VARS]int, num_goals)
		defer delete(weights)
		goals := make([]loki.Goal, num_goals)
		defer delete(goals)
		for k in 0 ..< num_goals {
			for &w in weights[k] {
				w = next(&rng, 7) - 3
			}
			goals[k] = {
				lits    = vars[:],
				weights = weights[k][:],
			}
		}

		// brute force: the smallest cost vector, compared goal by goal
		best: [3]int
		found := false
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
			cost: [3]int
			for k in 0 ..< num_goals {
				for w, v in weights[k] {
					if bits & (1 << uint(v)) != 0 {
						cost[k] += w
					}
				}
			}
			better := !found
			for k in 0 ..< num_goals {
				if found && cost[k] != best[k] {
					better = cost[k] < best[k]
					break
				}
			}
			if better {
				best = cost
				found = true
			}
		}

		result, costs, solution := loki.model_minimize_lex(&m, goals)
		defer delete(costs)
		defer delete(solution)
		if !found {
			testing.expectf(t, result == .Unsat, "case %d: got %v, want Unsat", case_i, result)
			continue
		}
		if !testing.expectf(t, result == .Sat, "case %d: got %v, want Sat", case_i, result) {
			continue
		}
		for k in 0 ..< num_goals {
			testing.expectf(
				t,
				costs[k] == best[k],
				"case %d: costs %v, want %v",
				case_i,
				costs,
				best[:num_goals],
			)

			// the solution really has that cost
			got := 0
			for w, v in weights[k] {
				if loki.lit_is_true(vars[v], solution) {
					got += w
				}
			}
			testing.expectf(
				t,
				got == costs[k],
				"case %d: goal %d's solution costs %d, not %d",
				case_i,
				k,
				got,
				costs[k],
			)
		}
		for c in clauses {
			ok := false
			for x in c {
				ok ||= loki.lit_is_true(loki.lit_from_dimacs(x), solution)
			}
			testing.expectf(t, ok, "case %d: solution breaks clause %v", case_i, c)
		}
	}
}
