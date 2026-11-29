#+private
package loki

import "core:testing"

// sum_fits at its edges: exactly SUM_LIMIT fits, one more doesn't, and
// min(int) never does, as a weight or as k.
@(test)
sum_fits_edges :: proc(t: ^testing.T) {
	testing.expect(t, sum_fits(nil, 0, 0))
	testing.expect(t, sum_fits([]int{SUM_LIMIT}, 1, 0))
	testing.expect(t, sum_fits([]int{-SUM_LIMIT}, 1, 0))
	testing.expect(t, sum_fits([]int{SUM_LIMIT - 1}, 1, -1))
	testing.expect(t, !sum_fits([]int{SUM_LIMIT, 1}, 2, 0))
	testing.expect(t, !sum_fits([]int{SUM_LIMIT}, 1, 1))
	testing.expect(t, !sum_fits([]int{max(int)}, 1, 0))
	testing.expect(t, !sum_fits([]int{min(int)}, 1, 0))
	testing.expect(t, !sum_fits(nil, 0, min(int)))
	testing.expect(t, !sum_fits(nil, 0, max(int)))

	// nil weights count 1 each
	testing.expect(t, sum_fits(nil, 3, SUM_LIMIT - 3))
	testing.expect(t, !sum_fits(nil, 3, SUM_LIMIT - 2))
}
