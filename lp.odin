package loki

import "core:math/bits"
import "core:slice"

// A linear program, solved with the bounded dual simplex method in floating
// point: minimize the sum of cost[j] * x[j] subject to
//
//     sum over j of a[i][j] * x[j] + s[i] = b[i]     for every row i,
//     lo[j] <= x[j] <= hi[j],    0 <= s[i] <= slack_hi[i],
//
// which is "row i <= b[i]" with a slack s[i]. Every bound is finite, as it is
// for loki's variables, so every basis can be made dual feasible by putting
// each nonbasic variable at the bound its reduced cost asks for. That's why
// the dual simplex is enough on its own: it starts from the all-slack basis,
// and after a bound change it starts again from the last basis, which is
// still dual feasible (CP-SAT's Glop does the same at every node).
//
// Nothing here is exact. The solver only takes multipliers from it, and
// re-derives every deduction in integers (see lp_solver.odin).

// LP_TOL is how far past a bound a value may be and still count as on it.
@(private)
LP_TOL :: 1e-7

// LP_SPARSE_WORK is what lp.work counts for one step of a sparse or branchy
// loop (a column, a nonzero, a row looked at), against 1 for a multiply-add
// in a dense loop, which runs many times faster. Measured: see
// LP_WORK_SECONDS.
@(private)
LP_SPARSE_WORK :: 16

// LP_PIVOT_TOL is the smallest pivot the ratio test accepts.
@(private)
LP_PIVOT_TOL :: 1e-9

// LP_STALL is how many pivots without progress lp_solve allows before it
// switches to Bland's rule (smallest index first), which can't cycle.
@(private)
LP_STALL :: 30

// LP_REFACTOR is how many pivots the basis takes as eta updates before it's
// factored again from scratch, so they don't pile up (see lp_basis.odin).
@(private)
LP_REFACTOR :: 64

// LP_DSE_MIN is the smallest a dual steepest-edge weight may get: the
// updates are approximate, and a weight near 0 would make its row look far
// more out of bounds than it is.
@(private)
LP_DSE_MIN :: 1e-6

// LP_Status is how a call to lp_solve ended.
@(private)
LP_Status :: enum {
	Optimal,
	Infeasible, // farkas_row holds the row that proves it
	Iteration_Limit,
}

// LP is a linear program and the state of its simplex. Columns 0..<n are the
// structural variables, and column n + i is row i's slack. Build it with
// lp_make, set the bounds, b and cost, and call lp_solve as often as needed.
@(private)
LP :: struct {
	m, n:           int,
	// the matrix, by column (structural columns only) and by row
	col_start:      []int,
	col_row:        []int,
	col_val:        []f64,
	row_start:      []int,
	row_col:        []int,
	row_val:        []f64,
	b:              []f64,
	lo, hi:         []f64, // by column, slacks included
	cost:           []f64, // by column, slacks included (0)
	// the simplex state
	head:           []int, // by row: the basic column
	pos:            []int, // by column: its row in the basis, or -1
	at_hi:          []bool, // by column: a nonbasic column sits at hi
	x:              []f64, // by column: current value
	basis:          LP_Basis, // the basis, factored (see lp_basis.odin)
	y:              []f64, // by row: duals, the cost of the basis times its inverse
	d:              []f64, // by column: reduced costs
	rho:            []f64, // scratch: row r of the basis inverse, by row
	alpha:          []f64, // scratch: the pivot row, by column
	w:              []f64, // scratch: the basis inverse times the entering column, by basis position
	dse:            bool, // dual steepest-edge pricing (see lp_dual); lp_make turns it on
	dse_w:          []f64, // by basis position: the weight of its row of the basis inverse (see lp_dual)
	tau:            []f64, // scratch: the basis inverse times the pivot row of the basis inverse
	delta:          []f64, // scratch: the basic values' change from the columns a ratio test flipped, by row
	flips:          [dynamic]int, // scratch: the columns the ratio test flipped to their other bound
	solve_out:      []f64, // scratch for lp_ftran and lp_btran
	pivots:         int, // since the last refactor
	farkas_row:     int,
	iterations:     int, // total, for statistics
	refactors:      int, // total, for statistics
	bland:          int, // pivots made under Bland's rule (stalled), total, for statistics
	breaks:         [dynamic]LP_Break, // scratch for the ratio test
	perturb:        bool, // perturb the costs while solving (see lp_solve); lp_make turns it on
	true_cost:      [dynamic]f64, // scratch for lp_solve
	work:           int, // multiply-adds, roughly: the LP's deterministic time
	// interrupt, if set, is asked before each pivot whether to stop there
	// (with .Iteration_Limit): the search's limits reach inside a long solve.
	interrupt:      proc(data: rawptr) -> bool,
	interrupt_data: rawptr,
}

// LP_Break is a breakpoint of the ratio test: column col, the dual step
// ratio at which its reduced cost reaches 0, and |alpha| there.
@(private)
LP_Break :: struct {
	col:   int,
	ratio: f64,
	alpha: f64,
}

// lp_dot is the dot product of a and b (the same length), with four sums
// so the additions don't wait on each other.
@(private)
lp_dot :: proc(a, b: []f64) -> f64 #no_bounds_check {
	s0, s1, s2, s3: f64
	n := len(a)
	i := 0
	for ; i + 4 <= n; i += 4 {
		s0 += a[i] * b[i]
		s1 += a[i + 1] * b[i + 1]
		s2 += a[i + 2] * b[i + 2]
		s3 += a[i + 3] * b[i + 3]
	}
	for ; i < n; i += 1 {
		s0 += a[i] * b[i]
	}
	return (s0 + s1) + (s2 + s3)
}

// lp_axpy adds f times x to y (the same length).
@(private)
lp_axpy :: proc(y: []f64, f: f64, x: []f64) #no_bounds_check {
	for i in 0 ..< len(y) {
		y[i] += f * x[i]
	}
}

// lp_break_sift restores the min-heap order (by ratio, then column) below
// heap[i].
@(private)
lp_break_sift :: proc(heap: []LP_Break, i: int) {
	less :: proc(a, b: LP_Break) -> bool {
		return a.ratio < b.ratio || a.ratio == b.ratio && a.col < b.col
	}
	i := i
	for {
		least := i
		l, r := 2 * i + 1, 2 * i + 2
		if l < len(heap) && less(heap[l], heap[least]) {
			least = l
		}
		if r < len(heap) && less(heap[r], heap[least]) {
			least = r
		}
		if least == i {
			return
		}
		heap[i], heap[least] = heap[least], heap[i]
		i = least
	}
}

// lp_make builds an LP with m rows and n structural columns from the
// coefficient triples rows[k], cols[k], vals[k] (no repeats). Bounds, b and
// cost start at 0; the basis is all slacks.
@(private)
lp_make :: proc(
	m, n: int,
	rows, cols: []int,
	vals: []f64,
	allocator := context.allocator,
) -> (
	lp: LP,
) {
	context.allocator = allocator
	lp.m, lp.n = m, n
	nnz := len(vals)
	lp.col_start = make([]int, n + 1)
	lp.col_row = make([]int, nnz)
	lp.col_val = make([]f64, nnz)
	lp.row_start = make([]int, m + 1)
	lp.row_col = make([]int, nnz)
	lp.row_val = make([]f64, nnz)
	for k in 0 ..< nnz {
		lp.col_start[cols[k] + 1] += 1
		lp.row_start[rows[k] + 1] += 1
	}
	for j in 0 ..< n {
		lp.col_start[j + 1] += lp.col_start[j]
	}
	for i in 0 ..< m {
		lp.row_start[i + 1] += lp.row_start[i]
	}
	cfill := make([]int, n)
	rfill := make([]int, m)
	defer delete(cfill)
	defer delete(rfill)
	for k in 0 ..< nnz {
		c, r := cols[k], rows[k]
		p := lp.col_start[c] + cfill[c]
		cfill[c] += 1
		lp.col_row[p], lp.col_val[p] = r, vals[k]
		q := lp.row_start[r] + rfill[r]
		rfill[r] += 1
		lp.row_col[q], lp.row_val[q] = c, vals[k]
	}

	total := n + m
	lp.b = make([]f64, m)
	lp.lo = make([]f64, total)
	lp.hi = make([]f64, total)
	lp.cost = make([]f64, total)
	lp.head = make([]int, m)
	lp.pos = make([]int, total)
	lp.at_hi = make([]bool, total)
	lp.x = make([]f64, total)
	lp.y = make([]f64, m)
	lp.solve_out = make([]f64, m)
	lp.basis = LP_Basis {
		head      = make([dynamic]int),
		row_pos   = make([dynamic]int),
		slack_of  = make([dynamic]int),
		structs   = make([dynamic]int),
		piv_row   = make([dynamic]int),
		piv_col   = make([dynamic]int),
		piv_val   = make([dynamic]f64),
		l_start   = make([dynamic]int),
		l_idx     = make([dynamic]int),
		l_val     = make([dynamic]f64),
		u_start   = make([dynamic]int),
		u_idx     = make([dynamic]int),
		u_val     = make([dynamic]f64),
		act_rows  = make([dynamic][dynamic]LU_Entry),
		act_cols  = make([dynamic][dynamic]int),
		col_count = make([dynamic]int),
		row_done  = make([dynamic]bool),
		col_done  = make([dynamic]bool),
		slot      = make([dynamic]int),
		eta_r     = make([dynamic]int),
		eta_piv   = make([dynamic]f64),
		eta_start = make([dynamic]int),
		eta_idx   = make([dynamic]int),
		eta_val   = make([dynamic]f64),
		scratch   = make([dynamic]f64),
		scratch2  = make([dynamic]f64),
	}
	lp.d = make([]f64, total)
	lp.rho = make([]f64, m)
	lp.alpha = make([]f64, total)
	lp.w = make([]f64, m)
	lp.dse_w = make([]f64, m)
	lp.tau = make([]f64, m)
	lp.delta = make([]f64, m)
	lp.flips = make([dynamic]int)
	lp.dse = true
	lp.breaks = make([dynamic]LP_Break)
	lp.true_cost = make([dynamic]f64)
	lp.perturb = true
	lp_reset_basis(&lp)
	return lp
}

// lp_add_rows adds k rows, given like lp_make's (rows[t] from 0 to k - 1
// for the new rows), and keeps the basis: each new row's slack becomes basic.
// The duals of the new rows are 0, so a dual feasible basis stays dual
// feasible, and the next lp_solve goes on from it (CP-SAT adds its lazy
// constraints this way). The basis is factored again: K, the block of its
// structural columns, is the same, but more rows now have a basic slack.
// The new rows' b and slack bounds start at 0, like lp_make's.
@(private)
lp_add_rows :: proc(
	lp: ^LP,
	k: int,
	rows, cols: []int,
	vals: []f64,
	allocator := context.allocator,
) {
	context.allocator = allocator
	if k == 0 {
		return
	}
	m, n := lp.m, lp.n
	m2 := m + k
	nnz := len(lp.row_col) + len(vals)

	// rows by row: the old ones, then the new ones in order
	row_start := make([]int, m2 + 1)
	row_col := make([]int, nnz)
	row_val := make([]f64, nnz)
	copy(row_start, lp.row_start)
	copy(row_col, lp.row_col)
	copy(row_val, lp.row_val)
	for t in 0 ..< len(vals) {
		row_start[m + rows[t] + 1] += 1
	}
	for i in m ..< m2 {
		row_start[i + 1] += row_start[i]
	}
	fill := make([]int, k)
	defer delete(fill)
	for t in 0 ..< len(vals) {
		r := rows[t]
		q := row_start[m + r] + fill[r]
		fill[r] += 1
		row_col[q], row_val[q] = cols[t], vals[t]
	}
	// and by column, rebuilt from the rows
	col_start := make([]int, n + 1)
	col_row := make([]int, nnz)
	col_val := make([]f64, nnz)
	for q in 0 ..< nnz {
		col_start[row_col[q] + 1] += 1
	}
	for j in 0 ..< n {
		col_start[j + 1] += col_start[j]
	}
	cfill := make([]int, n)
	defer delete(cfill)
	for i in 0 ..< m2 {
		for q in row_start[i] ..< row_start[i + 1] {
			c := row_col[q]
			p := col_start[c] + cfill[c]
			cfill[c] += 1
			col_row[p], col_val[p] = i, row_val[q]
		}
	}

	lp.work += LP_SPARSE_WORK * nnz // the new rows, and the matrix rebuilt

	grow :: proc(a: ^[]$T, size: int) {
		b := make([]T, size)
		copy(b, a^)
		delete(a^)
		a^ = b
	}
	delete(lp.row_start)
	delete(lp.row_col)
	delete(lp.row_val)
	delete(lp.col_start)
	delete(lp.col_row)
	delete(lp.col_val)
	lp.row_start, lp.row_col, lp.row_val = row_start, row_col, row_val
	lp.col_start, lp.col_row, lp.col_val = col_start, col_row, col_val
	total := n + m2
	grow(&lp.b, m2)
	grow(&lp.lo, total)
	grow(&lp.hi, total)
	grow(&lp.cost, total)
	grow(&lp.head, m2)
	grow(&lp.pos, total)
	grow(&lp.at_hi, total)
	grow(&lp.x, total)
	grow(&lp.y, m2)
	grow(&lp.d, total)
	grow(&lp.rho, m2)
	grow(&lp.alpha, total)
	grow(&lp.w, m2)
	grow(&lp.dse_w, m2)
	grow(&lp.tau, m2)
	grow(&lp.delta, m2)
	grow(&lp.solve_out, m2)
	for i in m ..< m2 {
		lp.head[i] = n + i
		lp.pos[n + i] = i
		// The new rows of the basis inverse are at least the unit vectors,
		// and the old rows don't change: 1 is a reference weight, as for a
		// slack basis.
		lp.dse_w[i] = 1
	}
	lp.m = m2
	// The new rows' slacks are basic, so K is the same, but the rows in T
	// grew: factor again (k^3, with k the structural columns, not m^3).
	if !lp_refactor(lp) {
		lp_reset_basis(lp)
	}
}

@(private)
lp_destroy :: proc(lp: ^LP, allocator := context.allocator) {
	context.allocator = allocator
	delete(lp.col_start)
	delete(lp.col_row)
	delete(lp.col_val)
	delete(lp.row_start)
	delete(lp.row_col)
	delete(lp.row_val)
	delete(lp.b)
	delete(lp.lo)
	delete(lp.hi)
	delete(lp.cost)
	delete(lp.head)
	delete(lp.pos)
	delete(lp.at_hi)
	delete(lp.x)
	lp_basis_destroy(&lp.basis)
	delete(lp.y)
	delete(lp.solve_out)
	delete(lp.d)
	delete(lp.rho)
	delete(lp.alpha)
	delete(lp.w)
	delete(lp.dse_w)
	delete(lp.tau)
	delete(lp.delta)
	delete(lp.flips)
	delete(lp.breaks)
	delete(lp.true_cost)
}

// lp_reset_basis makes every slack basic: the basis is the identity.
@(private)
lp_reset_basis :: proc(lp: ^LP) {
	for &p in lp.pos {
		p = -1
	}
	for i in 0 ..< lp.m {
		lp.head[i] = lp.n + i
		lp.pos[lp.n + i] = i
		lp.dse_w[i] = 1 // the basis inverse is the identity: every row has norm 1
	}
	ok := lp_refactor(lp) // k = 0: nothing to factor
	assert(ok)
}

// lp_compute fills in the nonbasic values (at the bound each reduced cost
// asks for), the duals, the reduced costs and the basic values, with solves
// against the factored basis.
@(private)
lp_compute :: proc(lp: ^LP) {
	m, n := lp.m, lp.n
	// duals: y^T B = the basic columns' costs (none: y = 0)
	any_cost := false
	for r in 0 ..< m {
		lp.y[r] = lp.cost[lp.head[r]]
		any_cost ||= lp.y[r] != 0
	}
	if any_cost {
		lp_btran(lp, lp.y[:m])
	}
	// reduced costs, and nonbasic columns to the bound that keeps them dual
	// feasible: lo when d > 0, hi when d < 0. At d = 0 either works, and the
	// column stays where it is: a column that just left the basis sits at
	// the bound it left at, and moving it would undo the pivot.
	for j in 0 ..< n + m {
		if lp.pos[j] >= 0 {
			lp.d[j] = 0
			continue
		}
		dj := lp.cost[j]
		if j >= n {
			dj -= lp.y[j - n]
		} else {
			for p in lp.col_start[j] ..< lp.col_start[j + 1] {
				dj -= lp.y[lp.col_row[p]] * lp.col_val[p]
			}
		}
		lp.d[j] = dj
		if dj < -LP_TOL {
			lp.at_hi[j] = true
		} else if dj > LP_TOL {
			lp.at_hi[j] = false
		}
		lp.x[j] = lp.hi[j] if lp.at_hi[j] else lp.lo[j]
	}
	// basic values: B x_B = b - the nonbasic columns at their values
	rhs := lp.w
	copy(rhs, lp.b)
	for j in 0 ..< n + m {
		if lp.pos[j] >= 0 || lp.x[j] == 0 {
			continue
		}
		if j >= n {
			rhs[j - n] -= lp.x[j]
		} else {
			for p in lp.col_start[j] ..< lp.col_start[j + 1] {
				rhs[lp.col_row[p]] -= lp.col_val[p] * lp.x[j]
			}
		}
	}
	lp_ftran(lp, rhs[:m])
	for r in 0 ..< m {
		lp.x[lp.head[r]] = rhs[r]
	}
}

// LP_PERTURB is the size of the cost perturbation, relative to 1 + |cost|.
@(private)
LP_PERTURB :: 1e-6

// lp_solve runs the dual simplex from the current basis until the LP is
// optimal, proven infeasible, or max_iterations pivots have been made, in
// all.
//
// With lp.perturb (the default), it first solves with the costs moved a
// little, as Glop's perturb_costs_in_dual_simplex does. With most costs 0, as
// in the solver's LPs (only the objective has a cost, and a model without one
// has none), every reduced cost is 0, every ratio test ties, and the dual
// objective can't move: the simplex stalls into Bland's rule, which crawls.
// (A feasibility LP of a year of shifts made no headway in 150 units that
// way; perturbed, it is solved in under 3 units.) The moves differ from
// column to column, so the ties break. Each goes the way the column's bound asks
// (up at lo, down at hi), which keeps the basis dual feasible, and its size
// comes from a hash of the column, so every run is the same. At that optimum
// the true costs go back and the dual simplex goes on from the same basis:
// lp_compute moves each column whose reduced cost now asks for its other
// bound, and a few more pivots fix what that broke. So the answer, its duals
// and its Farkas row are the true LP's. With no costs at all, the moved ones
// are an objective of their own, but every point that meets the rows is
// optimal for the true ones, so the second solve has nothing left to do.
// However the solve ends, even stopped early, the true costs are back.
@(private)
lp_solve :: proc(lp: ^LP, max_iterations: int) -> LP_Status {
	total := lp.n + lp.m
	if !lp.perturb {
		return lp_dual(lp, max_iterations)
	}
	has_cost := false
	for c in lp.cost[:total] {
		has_cost ||= c != 0
	}
	resize(&lp.true_cost, total)
	copy(lp.true_cost[:], lp.cost)
	// With no costs, only the structural columns move, and all of them up:
	// the moved costs then mean "each column as low as the rows allow", which
	// is how the search tries values, and the solution guides it (see
	// int_pick_unfixed). Moving the slacks too would make the duals nonzero
	// and send columns to their upper bounds before any pivot; moving a
	// column that sits at hi down would keep it there. Either way the LP's
	// solution would be some other corner: on small random integer models,
	// the search then took twice as long.
	moved := total if has_cost else lp.n
	for j in 0 ..< moved {
		// splitmix64 of j: a fixed number in [0, 1) for each column
		z := u64(j) + 0x9e3779b97f4a7c15
		z = (z ~ (z >> 30)) * 0xbf58476d1ce4e5b9
		z = (z ~ (z >> 27)) * 0x94d049bb133111eb
		z ~= z >> 31
		u := f64(z >> 11) / f64(u64(1) << 53)
		size := LP_PERTURB * (1 + abs(lp.cost[j])) * (1 + u)
		lp.cost[j] += -size if lp.at_hi[j] && has_cost else size
	}
	lp.work += LP_SPARSE_WORK * total
	before := lp.iterations
	status := lp_dual(lp, max_iterations)
	copy(lp.cost, lp.true_cost[:])
	if status != .Optimal {
		return status // a Farkas row doesn't depend on the costs
	}
	return lp_dual(lp, max_iterations - (lp.iterations - before))
}

// lp_dual is lp_solve's dual simplex, with the costs as they are.
@(private)
lp_dual :: proc(lp: ^LP, max_iterations: int) -> LP_Status {
	m, n := lp.m, lp.n
	stalled, last := 0, min(f64)
	// After each pivot the values are updated from the pivot's own vectors
	// (see lp_pivot_values); lp_compute works them out afresh at the start,
	// after each refactor, and before an answer, so drift can't build up and
	// every answer, with the duals the solver takes from it, is computed
	// from scratch. fresh: the values are lp_compute's, for this basis.
	need, fresh := true, false
	for it := 0;; it += 1 {
		if lp.pivots >= LP_REFACTOR {
			if !lp_refactor(lp) {
				lp_reset_basis(lp)
			}
			need = true
		}
		if need {
			lp_compute(lp) // the solves count their own work
			lp.work += LP_SPARSE_WORK * (2 * len(lp.col_row) + n + m) // with what follows
			need, fresh = false, true
		} else {
			lp.work += n + m + LP_SPARSE_WORK * m // the dual objective, and the leaving row
		}

		// The dual objective never goes down; a pivot that doesn't raise it
		// is degenerate, and a run of them can cycle.
		obj := lp_dual_objective(lp)
		if obj > last + 1e-9 {
			stalled, last = 0, obj
		} else {
			stalled += 1
		}
		bland := stalled > LP_STALL

		// leaving row: under dual steepest-edge pricing (lp.dse, Forrest and
		// Goldfarb's, as in Glop), the basic value furthest outside its
		// bounds relative to the norm of its row of the basis inverse, which
		// measures how far the dual moves along that edge: out^2 / dse_w[i].
		// Without it, the basic value furthest outside its bounds. Under
		// Bland's rule, the outside one with the smallest column index.
		r, worst := -1, 0.0
		for i in 0 ..< m {
			c := lp.head[i]
			v := lp.x[c]
			out := max(lp.lo[c] - v, v - lp.hi[c])
			if out <= LP_TOL {
				continue
			}
			score := out * out / lp.dse_w[i] if lp.dse else out
			better := (r < 0 || c < lp.head[r]) if bland else score > worst
			if better {
				r, worst = i, score
			}
		}
		if r < 0 {
			if !fresh {
				need = true // check with values worked out afresh
				continue
			}
			return .Optimal
		}
		if it >= max_iterations || lp.interrupt != nil && lp.interrupt(lp.interrupt_data) {
			return .Iteration_Limit
		}
		leaving := lp.head[r]
		increase := lp.x[leaving] < lp.lo[leaving] // it must go up to lo

		// pivot row: alpha[j] = row r of the basis inverse times column j
		for i in 0 ..< m {
			lp.rho[i] = 0
		}
		lp.rho[r] = 1
		lp_btran(lp, lp.rho[:m])
		for &a in lp.alpha {
			a = 0
		}
		for i in 0 ..< m {
			ri := lp.rho[i]
			if ri == 0 {
				continue
			}
			lp.alpha[n + i] = ri
			for p in lp.row_start[i] ..< lp.row_start[i + 1] {
				lp.alpha[lp.row_col[p]] += ri * lp.row_val[p]
			}
		}

		// ratio test: x[leaving] = beta - sum of alpha[j] * x[j], so it goes
		// up when a column with alpha < 0 rises or one with alpha > 0 falls.
		// Each eligible column j is a breakpoint at |d[j]| / |alpha[j]|: past
		// it, j's reduced cost changes sign.
		clear(&lp.breaks)
		clear(&lp.flips)
		for j in 0 ..< n + m {
			if lp.pos[j] >= 0 || lp.hi[j] - lp.lo[j] <= 0 {
				continue
			}
			a := lp.alpha[j]
			if abs(a) < LP_PIVOT_TOL {
				continue
			}
			can_rise := !lp.at_hi[j]
			ok := (a < 0) == can_rise if increase else (a > 0) == can_rise
			if ok {
				append(&lp.breaks, LP_Break{j, abs(lp.d[j]) / abs(a), abs(a)})
			}
		}
		q := -1
		if bland {
			// the smallest ratio, ties to the smallest index: can't cycle
			best := max(f64)
			for b in lp.breaks {
				if b.ratio < best - 1e-12 {
					q, best = b.col, b.ratio
				}
			}
		} else if len(lp.breaks) > 0 {
			// Bound flipping (Glop's long-step ratio test): passing a
			// breakpoint moves column j to its other bound, which changes
			// x[leaving] by |alpha[j]| times j's range. While that still
			// leaves x[leaving] outside its bound, the dual objective keeps
			// rising, so go on to the next breakpoint, and move the column
			// passed to its other bound. (Past its breakpoint its reduced cost
			// has the other sign, or is 0, so either bound keeps it dual
			// feasible.) The flip is made here, in at_hi, and listed in
			// lp.flips for lp_pivot_values to move the values.
			// In ratio order, but only as far as needed, usually a few: a heap,
			// not a sort, as Glop's ratio test does.
			heap := lp.breaks[:]
			for i := len(heap) / 2 - 1; i >= 0; i -= 1 {
				lp_break_sift(heap, i)
			}
			lp.work += LP_SPARSE_WORK * len(heap)
			pop :: proc(lp: ^LP, heap: ^[]LP_Break) -> LP_Break {
				h := heap^
				top := h[0]
				h[0] = h[len(h) - 1]
				heap^ = h[:len(h) - 1]
				lp_break_sift(heap^, 0)
				lp.work += LP_SPARSE_WORK * (1 + int(bits.log2(uint(len(h)))))
				return top
			}
			gap := lp.lo[leaving] - lp.x[leaving] if increase else lp.x[leaving] - lp.hi[leaving]
			b := pop(lp, &heap)
			for len(heap) > 0 {
				step := b.alpha * (lp.hi[b.col] - lp.lo[b.col])
				if step >= gap {
					break
				}
				gap -= step
				lp.at_hi[b.col] = !lp.at_hi[b.col]
				append(&lp.flips, b.col)
				b = pop(lp, &heap)
			}
			// among the breakpoints at about the same ratio, the largest
			// pivot, for accuracy
			q = b.col
			best_alpha := b.alpha
			for len(heap) > 0 && heap[0].ratio <= b.ratio + 1e-12 {
				tie := pop(lp, &heap)
				if tie.alpha > best_alpha {
					q, best_alpha = tie.col, tie.alpha
				}
			}
		}
		if q < 0 {
			if !fresh {
				need = true // the row may only look out of bounds: check afresh
				continue
			}
			lp.farkas_row = r
			return .Infeasible
		}

		// w = the basis inverse times the entering column, then the update
		for i in 0 ..< m {
			lp.w[i] = 0
		}
		if q >= n {
			lp.w[q - n] = 1
		} else {
			for p in lp.col_start[q] ..< lp.col_start[q + 1] {
				lp.w[lp.col_row[p]] = lp.col_val[p]
			}
		}
		lp_ftran(lp, lp.w[:m])
		lp.work += LP_SPARSE_WORK * (2 * len(lp.col_row) + n + m) // pivot row and ratio test
		piv := lp.w[r]
		if abs(piv) < LP_PIVOT_TOL {
			// the factors have drifted: start again from fresh ones (and
			// fresh values: the ratio test's flips aren't in them)
			if !lp_refactor(lp) {
				lp_reset_basis(lp)
			}
			need = true
			continue
		}
		lp_pivot_values(lp, r, q, increase)
		fresh = false
		if lp.dse {
			lp_dse_update(lp, r)
		}
		lp_eta_push(lp, r, lp.w[:m])
		lp.pos[leaving] = -1
		lp.at_hi[leaving] = !increase // it leaves at the bound it was pushed to
		lp.head[r] = q
		lp.pos[q] = r
		lp.pivots += 1
		lp.iterations += 1
		lp.bland += 1 if bland else 0
	}
}

// lp_pivot_values updates the values for the pivot about to be made, column
// q into row r, with lp.alpha the pivot row (row r of the basis inverse times
// every column) and lp.w the entering column through the basis inverse, as
// lp_compute would find them after it. The reduced costs move along the
// pivot row: d[j] -= (d[q] / alpha[q]) alpha[j], which makes d[q] 0, and the
// leaving column's -d[q] / alpha[q]. The columns the ratio test flipped
// (lp.flips) move to their other bound, and the basic values make up for
// them: one more solve, with their columns added up. Then q moves by just
// what puts the leaving value on the bound it was pushed to, and the basic
// values with it, along w.
@(private)
lp_pivot_values :: proc(lp: ^LP, r, q: int, increase: bool) {
	m, n := lp.m, lp.n
	leaving := lp.head[r]
	step := lp.d[q] / lp.alpha[q]
	if step != 0 {
		for j in 0 ..< n + m {
			if lp.pos[j] < 0 && lp.alpha[j] != 0 {
				lp.d[j] -= step * lp.alpha[j]
			}
		}
	}
	lp.d[q] = 0
	lp.d[leaving] = -step
	lp.work += LP_SPARSE_WORK * (n + m)

	if len(lp.flips) > 0 {
		delta := lp.delta[:m]
		slice.zero(delta)
		moved := 0
		for j in lp.flips {
			to := lp.hi[j] if lp.at_hi[j] else lp.lo[j]
			dx := to - lp.x[j]
			lp.x[j] = to
			if j >= n {
				delta[j - n] += dx
				moved += 1
			} else {
				for p in lp.col_start[j] ..< lp.col_start[j + 1] {
					delta[lp.col_row[p]] += lp.col_val[p] * dx
				}
				moved += lp.col_start[j + 1] - lp.col_start[j]
			}
		}
		lp_ftran(lp, delta)
		for i in 0 ..< m {
			lp.x[lp.head[i]] -= delta[i]
		}
		lp.work += LP_SPARSE_WORK * moved + m
	}

	target := lp.lo[leaving] if increase else lp.hi[leaving]
	theta := (lp.x[leaving] - target) / lp.w[r]
	if theta != 0 {
		for i in 0 ..< m {
			if lp.w[i] != 0 {
				lp.x[lp.head[i]] -= theta * lp.w[i]
			}
		}
		lp.x[q] += theta
	}
	lp.x[leaving] = target
	lp.work += m
}

// lp_dse_update updates the dual steepest-edge weights for the pivot about
// to be made on row r, with lp.rho row r of the basis inverse and lp.w the
// entering column through it (Forrest and Goldfarb's update for the dual).
// After the pivot, row r of the inverse is rho / w[r], and each other row i
// loses w[i] / w[r] times rho, so its squared norm becomes
//
//     dse_w[i] - 2 (w[i] / w[r]) tau[i] + (w[i] / w[r])^2 |rho|^2,
//
// where tau = the basis inverse times rho holds the dot products of rho with
// every row of the inverse: one more solve per pivot. |rho|^2 is exact; the
// other weights carry the error of each update (and start from 1 for a slack
// row that may not be one), so they are kept above LP_DSE_MIN.
@(private)
lp_dse_update :: proc(lp: ^LP, r: int) {
	m := lp.m
	rho := lp.rho[:m]
	norm := lp_dot(rho, rho)
	copy(lp.tau[:m], rho)
	lp_ftran(lp, lp.tau[:m]) // with the basis before the pivot
	piv := lp.w[r]
	for i in 0 ..< m {
		a := lp.w[i]
		if a == 0 || i == r {
			continue
		}
		ratio := a / piv
		lp.dse_w[i] = max(lp.dse_w[i] + ratio * (ratio * norm - 2 * lp.tau[i]), LP_DSE_MIN)
	}
	lp.dse_w[r] = max(norm / (piv * piv), LP_DSE_MIN)
	lp.work += m + LP_SPARSE_WORK * m // the norm, and the update
}

// lp_dual_objective is the objective's value at the current values, basic
// ones included even outside their bounds: in the dual simplex it only ever
// goes up.
@(private)
lp_dual_objective :: proc(lp: ^LP) -> f64 {
	v: f64
	for j in 0 ..< lp.n + lp.m {
		v += lp.cost[j] * lp.x[j]
	}
	return v
}

// lp_objective is the objective's value at the current solution.
@(private)
lp_objective :: proc(lp: ^LP) -> f64 {
	v: f64
	for j in 0 ..< lp.n {
		v += lp.cost[j] * lp.x[j]
	}
	return v
}
