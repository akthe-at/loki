package loki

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

// LP_REFACTOR is how many pivots the basis inverse takes before it's
// computed again from scratch, so rounding errors don't pile up.
@(private)
LP_REFACTOR :: 64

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
	m, n:       int,
	// the matrix, by column (structural columns only) and by row
	col_start:  []int,
	col_row:    []int,
	col_val:    []f64,
	row_start:  []int,
	row_col:    []int,
	row_val:    []f64,
	b:          []f64,
	lo, hi:     []f64, // by column, slacks included
	cost:       []f64, // by column, slacks included (0)
	// the simplex state
	head:       []int, // by row: the basic column
	pos:        []int, // by column: its row in the basis, or -1
	at_hi:      []bool, // by column: a nonbasic column sits at hi
	x:          []f64, // by column: current value
	binv:       []f64, // basis inverse, m x m, row-major
	y:          []f64, // by row: duals, cost of the basis times binv
	d:          []f64, // by column: reduced costs
	rho:        []f64, // scratch: a row of binv
	alpha:      []f64, // scratch: the pivot row, by column
	w:          []f64, // scratch: binv times the entering column
	pivots:     int, // since the last refactor
	farkas_row: int,
	iterations: int, // total, for statistics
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
	lp.binv = make([]f64, m * m)
	lp.y = make([]f64, m)
	lp.d = make([]f64, total)
	lp.rho = make([]f64, m)
	lp.alpha = make([]f64, total)
	lp.w = make([]f64, m)
	lp_reset_basis(&lp)
	return lp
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
	delete(lp.binv)
	delete(lp.y)
	delete(lp.d)
	delete(lp.rho)
	delete(lp.alpha)
	delete(lp.w)
}

// lp_reset_basis makes every slack basic: binv is the identity.
@(private)
lp_reset_basis :: proc(lp: ^LP) {
	for &p in lp.pos {
		p = -1
	}
	for i in 0 ..< lp.m {
		lp.head[i] = lp.n + i
		lp.pos[lp.n + i] = i
	}
	for &v in lp.binv {
		v = 0
	}
	for i in 0 ..< lp.m {
		lp.binv[i * lp.m + i] = 1
	}
	lp.pivots = 0
}

// lp_refactor computes binv again from the basis columns, by Gauss-Jordan
// elimination with partial pivoting. It reports false if the basis is
// singular (then the caller falls back to the all-slack basis).
@(private)
lp_refactor :: proc(lp: ^LP) -> bool {
	m := lp.m
	if m == 0 {
		return true
	}
	bm := make([]f64, m * m) // the basis matrix, row-major
	defer delete(bm)
	for r in 0 ..< m {
		c := lp.head[r]
		if c >= lp.n {
			bm[(c - lp.n) * m + r] = 1
		} else {
			for p in lp.col_start[c] ..< lp.col_start[c + 1] {
				bm[lp.col_row[p] * m + r] = lp.col_val[p]
			}
		}
	}
	inv := lp.binv
	for &v in inv {
		v = 0
	}
	for i in 0 ..< m {
		inv[i * m + i] = 1
	}
	for col in 0 ..< m {
		piv, best := -1, 1e-11
		for r in col ..< m {
			if abs(bm[r * m + col]) > best {
				piv, best = r, abs(bm[r * m + col])
			}
		}
		if piv < 0 {
			return false
		}
		if piv != col {
			for k in 0 ..< m {
				bm[piv * m + k], bm[col * m + k] = bm[col * m + k], bm[piv * m + k]
				inv[piv * m + k], inv[col * m + k] = inv[col * m + k], inv[piv * m + k]
			}
		}
		f := 1 / bm[col * m + col]
		for k in 0 ..< m {
			bm[col * m + k] *= f
			inv[col * m + k] *= f
		}
		for r in 0 ..< m {
			if r == col || bm[r * m + col] == 0 {
				continue
			}
			g := bm[r * m + col]
			for k in 0 ..< m {
				bm[r * m + k] -= g * bm[col * m + k]
				inv[r * m + k] -= g * inv[col * m + k]
			}
		}
	}
	// inv now inverts the basis with its columns in head order.
	lp.pivots = 0
	return true
}

// lp_compute fills in the nonbasic values (at the bound each reduced cost
// asks for), the duals, the reduced costs and the basic values, from binv.
@(private)
lp_compute :: proc(lp: ^LP) {
	m, n := lp.m, lp.n
	// duals: y = cost of the basis times binv
	for i in 0 ..< m {
		lp.y[i] = 0
	}
	for r in 0 ..< m {
		cb := lp.cost[lp.head[r]]
		if cb == 0 {
			continue
		}
		for i in 0 ..< m {
			lp.y[i] += cb * lp.binv[r * m + i]
		}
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
	// basic values: binv times (b - the nonbasic columns at their values)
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
	for r in 0 ..< m {
		v: f64
		for i in 0 ..< m {
			v += lp.binv[r * m + i] * rhs[i]
		}
		lp.x[lp.head[r]] = v
	}
}

// lp_solve runs the dual simplex from the current basis until the LP is
// optimal, proven infeasible, or max_iterations pivots have been made.
@(private)
lp_solve :: proc(lp: ^LP, max_iterations: int) -> LP_Status {
	m, n := lp.m, lp.n
	stalled, last := 0, min(f64)
	for it := 0;; it += 1 {
		if lp.pivots >= LP_REFACTOR {
			if !lp_refactor(lp) {
				lp_reset_basis(lp)
			}
		}
		lp_compute(lp) // the solves count their own work
		lp.work += LP_SPARSE_WORK * (2 * len(lp.col_row) + n + m)

		// The dual objective never goes down; a pivot that doesn't raise it
		// is degenerate, and a run of them can cycle.
		obj := lp_dual_objective(lp)
		if obj > last + 1e-9 {
			stalled, last = 0, obj
		} else {
			stalled += 1
		}
		bland := stalled > LP_STALL

		// leaving row: the basic value furthest outside its bounds (under
		// Bland's rule, the outside one with the smallest column index)
		r, worst := -1, LP_TOL
		for i in 0 ..< m {
			c := lp.head[i]
			v := lp.x[c]
			out := max(lp.lo[c] - v, v - lp.hi[c])
			if out <= LP_TOL {
				continue
			}
			better := (r < 0 || c < lp.head[r]) if bland else out > worst
			if better {
				r, worst = i, out
			}
		}
		if r < 0 {
			return .Optimal
		}
		if it >= max_iterations {
			return .Iteration_Limit
		}
		leaving := lp.head[r]
		increase := lp.x[leaving] < lp.lo[leaving] // it must go up to lo

		// pivot row: alpha[j] = row r of binv times column j
		for i in 0 ..< m {
			lp.rho[i] = lp.binv[r * m + i]
		}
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
		// up when a column with alpha < 0 rises or one with alpha > 0 falls
		q, best_ratio, best_alpha := -1, max(f64), 0.0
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
			if !ok {
				continue
			}
			ratio := abs(lp.d[j]) / abs(a)
			// ties: the largest pivot, for accuracy; under Bland's rule the
			// smallest index (j only grows, so the first one found)
			tie := ratio <= best_ratio + 1e-12
			if ratio < best_ratio - 1e-12 || (tie && !bland && abs(a) > best_alpha) {
				q, best_ratio, best_alpha = j, ratio, abs(a)
			}
		}
		if q < 0 {
			lp.farkas_row = r
			return .Infeasible
		}

		// w = binv times the entering column, then the product-form update
		if q >= n {
			for i in 0 ..< m {
				lp.w[i] = lp.binv[i * m + (q - n)]
			}
		} else {
			for i in 0 ..< m {
				lp.w[i] = 0
			}
			for p in lp.col_start[q] ..< lp.col_start[q + 1] {
				row, v := lp.col_row[p], lp.col_val[p]
				for i in 0 ..< m {
					lp.w[i] += lp.binv[i * m + row] * v
				}
			}
		}
		piv := lp.w[r]
		if abs(piv) < LP_PIVOT_TOL {
			// the inverse has drifted: start again from a fresh one
			if !lp_refactor(lp) {
				lp_reset_basis(lp)
			}
			continue
		}
		for k in 0 ..< m {
			lp.binv[r * m + k] /= piv
		}
		for i in 0 ..< m {
			if i == r || lp.w[i] == 0 {
				continue
			}
			f := lp.w[i]
			for k in 0 ..< m {
				lp.binv[i * m + k] -= f * lp.binv[r * m + k]
			}
		}
		lp.pos[leaving] = -1
		lp.at_hi[leaving] = !increase // it leaves at the bound it was pushed to
		lp.head[r] = q
		lp.pos[q] = r
		lp.pivots += 1
		lp.iterations += 1
	}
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
