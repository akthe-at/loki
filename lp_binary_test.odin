#+private
package loki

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
