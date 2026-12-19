#+private
package loki

import "core:math/rand"
import "core:testing"
import "core:time"

when #config(LOKI_EXPERIMENTAL_PB, false) {
	@(test)
	pb_signed_prices :: proc(t: ^testing.T) {
		// x + 2y + slack = 3. A branch confines slack to [1, 2].
		// The feasible pairs are (0, 1) and (1, 0). Minimize x - y.
		tree := PB_Tree {
			lp   = lp_make(1, 2, []int{0, 0}, []int{0, 1}, []f64{1, 2}),
			best = []bool{true, false},
			cost = 1,
		}
		defer lp_destroy(&tree.lp)
		tree.lp.hi[0], tree.lp.hi[1] = 1, 1
		tree.lp.lo[2], tree.lp.hi[2] = 1, 2
		tree.rhs[0] = 3
		tree.objective[0], tree.objective[1] = 1, -1
		// No multiplier may rule out the improving assignment, even a
		// stale, rounded or arbitrarily bad simplex suggestion.
		for v in ([8]f64{-1e7, -200, -1.333, -0.01, 0, 0.5, 1, 999999}) {
			testing.expect(t, !pb_cut(&tree, []f64{v}, 1, false))
			testing.expect(t, !pb_cut(&tree, []f64{v}, 1, true))
		}
		// Fix x=1. A positive price on the lower slack bound rules out
		// y=1 for the strict cutoff, while y=0 remains feasible.
		tree.lp.lo[0] = 1
		testing.expect(t, pb_cut(&tree, []f64{0.5}, 1, false))
		testing.expect(t, !pb_cut(&tree, []f64{1}, 1, true))
		// Fix x=y=0. A negative price uses the upper slack bound.
		tree.lp.lo[0], tree.lp.hi[0], tree.lp.hi[1] = 0, 0, 0
		testing.expect(t, pb_cut(&tree, []f64{-1}, 1, true))
	}

	@(test)
	pb_cost_fixing :: proc(t: ^testing.T) {
		// From incumbent zero, 7x - 5y + 4z + 10w must reach -1.
		// Thus x=0, y=1, and z is still free (the cutoff includes -1).
		// w is deliberately left for branching.
		tree := PB_Tree {
			lp   = lp_make(0, 4, nil, nil, nil),
			best = []bool{false, false, false, false},
		}
		defer lp_destroy(&tree.lp)
		tree.objective[0], tree.objective[1] = 7, -5
		tree.objective[2], tree.objective[3] = 4, 10
		for &v in tree.lp.hi {v = 1}
		fix := PB_Fix {
			split = 3,
		}
		testing.expect(t, !pb_cut(&tree, nil, -1, false, &fix))
		testing.expect_value(t, fix.n, 2)
		testing.expect_value(t, tree.lp.hi[0], 0)
		testing.expect_value(t, tree.lp.lo[1], 1)
		for j in 2 ..< 4 {
			testing.expect_value(t, tree.lp.lo[j], 0)
			testing.expect_value(t, tree.lp.hi[j], 1)
		}
	}

	@(test)
	pb_shape :: proc(t: ^testing.T) {
		m: Model
		defer model_destroy(&m)
		x, y, z := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
		add_clause(&m, x, y)
		// y OR !z encoded as !y + z <= 1.
		add_linear(&m, []Literal{lit_not(y), z}, nil, .Le, 1)
		direction: [128]int
		testing.expect_value(t, pb_method(m.formula, &direction), PB_Method.Boolean)
		testing.expect_value(t, direction[lit_var(y)], 1)
		testing.expect_value(t, direction[lit_var(z)], -1)
		goal := Goal {
			lits    = {x, y, z},
			weights = {3, 4, -2},
		}
		search := Search {
			time_limit = time.Second,
		}
		result, cost, solution := experimental_pb(&m, goal, &search, adaptive = true)
		defer delete(solution)
		testing.expect_value(t, result, Result.Sat)
		testing.expect_value(t, cost, 2)
		testing.expect(t, search.optimal && formula_satisfied(m.formula, solution))
		add_clause(&m, lit_not(x), z)
		direction = {}
		testing.expect_value(t, pb_method(m.formula, &direction), PB_Method.Default)
		add_linear(&m, []Literal{x, y, z}, []int{2, 3, 5}, .Le, 6)
		direction = {}
		testing.expect_value(t, pb_method(m.formula, &direction), PB_Method.Slack)
	}

	// Half the instances have one helpful direction per variable.
	// The others include opposing rows and can be infeasible.
	@(test)
	pb_adaptive_enumeration :: proc(t: ^testing.T) {
		rand.reset(9051)
		for trial in 0 ..< 500 {
			m: Model
			defer model_destroy(&m)
			lits, terms: [8]Literal
			weights, coeff: [8]int
			for &l, j in lits {
				l = new_bool_var(&m)
				terms[j] = l if rand.int_max(2) == 0 else lit_not(l)
				weights[j] = rand.int_max(31) - 15
				if trial % 3 == 0 {add_hint(&m, l, j % 2 == 0)}
			}
			for i in 0 ..< 6 {
				for &a, j in coeff {
					a = rand.int_max(6)
					if trial % 2 == 1 && rand.int_max(3) == 0 {a = -a}
				}
				add_linear(&m, terms[:], coeff[:], .Le, rand.int_max(16))
			}
			goal := Goal {
				lits    = lits[:],
				weights = weights[:],
			}
			best := max(int)
			for mask in 0 ..< 256 {
				values: [8]bool
				for &bit, j in values {bit = mask & (1 << uint(j)) != 0}
				if formula_satisfied(m.formula, values[:]) {
					best = min(best, goal_cost(goal, Snapshot{bools = values[:]}))
				}
			}
			search := Search {
				time_limit = time.Second,
			}
			result, cost, solution := experimental_pb(&m, goal, &search, adaptive = true)
			defer delete(solution)
			if best == max(int) {
				testing.expect_value(t, result, Result.Unsat)
			} else if testing.expect_value(t, result, Result.Sat) {
				testing.expect(t, search.optimal && formula_satisfied(m.formula, solution))
				testing.expect_value(t, cost, best)
				testing.expect_value(t, search.bound, best)
				testing.expect_value(t, goal_cost(goal, Snapshot{bools = solution}), best)
			}
		}
	}

	@(test)
	pb_expired_node :: proc(t: ^testing.T) {
		search := Search {
			time_limit = time.Millisecond,
		}
		tree := PB_Tree {
			search = &search,
			start  = time.tick_add(time.tick_now(), -time.Second),
		}
		testing.expect(t, !pb_visit(&tree, 0))
		testing.expect(t, !search.optimal)
	}
}
