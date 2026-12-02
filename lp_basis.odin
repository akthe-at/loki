package loki

// The simplex's basis B, factored. Column r of B is the column of head[r]: a
// slack's column is a unit vector, a structural one a sparse column of the
// matrix. Instead of keeping B's inverse (m x m, and 2m^3 to rebuild), the
// simplex solves with B and with B transposed:
//
//     lp_ftran: B z = v       (z = B^-1 v, by basis position)
//     lp_btran: y^T B = c^T   (y^T = c^T B^-1, by row)
//
// lp_refactor factors B as it is: the rows whose slack is basic (T) are
// solved by substitution, so only the block K of the structural basic
// columns on the other rows (R) needs an LU factorization, k x k for k
// structural columns. In the solver's LPs most of the basis is slacks, so k
// is well under m. After each pivot, B changes in one column, and rather
// than factor again, lp_eta_push records the change as an eta vector
// (the product form of the inverse); solves apply them after the LU, and
// lp_refactor starts afresh every LP_REFACTOR pivots.

// LP_SINGULAR is the smallest pivot the LU accepts.
@(private)
LP_SINGULAR :: 1e-11

// LP_PIVOT_THRESHOLD is how small a pivot may be against the largest entry
// in its column (threshold partial pivoting): smaller is sparser, bigger is
// more stable.
@(private)
LP_PIVOT_THRESHOLD :: 0.1

// LP_MARKOWITZ_COLUMNS is how many of the sparsest columns each pivot
// search looks at.
@(private)
LP_MARKOWITZ_COLUMNS :: 4

// LU_Entry is an entry of a row of the matrix being eliminated.
@(private)
LU_Entry :: struct {
	col: int,
	val: f64,
}

// LP_Basis is the factored basis, as it was at the last refactor, and the
// etas since.
@(private)
LP_Basis :: struct {
	head:      [dynamic]int, // head at the refactor
	row_pos:   [dynamic]int, // by row: its index in K (in R), or -1 (in T)
	slack_of:  [dynamic]int, // by row in T: the basis position of its slack
	structs:   [dynamic]int, // by K column: its basis position
	k:         int,
	// The LU of K, by elimination step s: the pivot K[piv_row[s]][piv_col[s]]
	// = piv_val[s]; L's multipliers (row r took mult times the pivot row),
	// l_idx/l_val[l_start[s]:l_start[s + 1]]; and U's row s off the diagonal,
	// u_idx/u_val[u_start[s]:u_start[s + 1]] (by K column).
	piv_row:   [dynamic]int,
	piv_col:   [dynamic]int,
	piv_val:   [dynamic]f64,
	l_start:   [dynamic]int,
	l_idx:     [dynamic]int,
	l_val:     [dynamic]f64,
	u_start:   [dynamic]int,
	u_idx:     [dynamic]int,
	u_val:     [dynamic]f64,
	// scratch for the elimination: the active matrix by row and by column
	act_rows:  [dynamic][dynamic]LU_Entry,
	act_cols:  [dynamic][dynamic]int, // rows with an entry in the column (some no longer active)
	col_count: [dynamic]int,
	row_done:  [dynamic]bool,
	col_done:  [dynamic]bool,
	slot:      [dynamic]int, // by K column: its index in the row being updated, or -1
	eta_r:     [dynamic]int, // by eta: the basis position it replaced
	eta_piv:   [dynamic]f64, // by eta: w[r]
	eta_start: [dynamic]int, // by eta: where its entries start in eta_idx / eta_val
	eta_idx:   [dynamic]int,
	eta_val:   [dynamic]f64, // w[i] for i != r
	scratch:   [dynamic]f64, // k
	scratch2:  [dynamic]f64, // k
}

@(private)
lp_basis_destroy :: proc(f: ^LP_Basis) {
	delete(f.head)
	delete(f.row_pos)
	delete(f.slack_of)
	delete(f.structs)
	delete(f.piv_row)
	delete(f.piv_col)
	delete(f.piv_val)
	delete(f.l_start)
	delete(f.l_idx)
	delete(f.l_val)
	delete(f.u_start)
	delete(f.u_idx)
	delete(f.u_val)
	for &r in f.act_rows {
		delete(r)
	}
	delete(f.act_rows)
	for &c in f.act_cols {
		delete(c)
	}
	delete(f.act_cols)
	delete(f.col_count)
	delete(f.row_done)
	delete(f.col_done)
	delete(f.slot)
	delete(f.eta_r)
	delete(f.eta_piv)
	delete(f.eta_start)
	delete(f.eta_idx)
	delete(f.eta_val)
	delete(f.scratch)
	delete(f.scratch2)
}

// lp_refactor factors the current basis and drops the etas. It reports false
// if the basis is singular (then the caller falls back to the all-slack
// basis).
@(private)
lp_refactor :: proc(lp: ^LP) -> bool {
	f := &lp.basis
	m, n := lp.m, lp.n
	resize(&f.head, m)
	resize(&f.row_pos, m)
	resize(&f.slack_of, m)
	clear(&f.structs)
	clear(&f.eta_r)
	clear(&f.eta_piv)
	clear(&f.eta_start)
	clear(&f.eta_idx)
	clear(&f.eta_val)
	copy(f.head[:], lp.head[:m])
	for i in 0 ..< m {
		f.row_pos[i], f.slack_of[i] = 0, -1
	}
	for c, r in f.head {
		if c >= n {
			f.slack_of[c - n] = r
			f.row_pos[c - n] = -1
		} else {
			append(&f.structs, r)
		}
	}
	k := 0
	for i in 0 ..< m {
		if f.row_pos[i] >= 0 {
			f.row_pos[i] = k
			k += 1
		}
	}
	lp.refactors += 1
	lp.pivots = 0
	if k != len(f.structs) {
		return false // can't happen for a real basis: m columns, m rows
	}
	f.k = k
	resize(&f.scratch, k)
	resize(&f.scratch2, k)
	clear(&f.piv_row)
	clear(&f.piv_col)
	clear(&f.piv_val)
	clear(&f.l_start)
	clear(&f.l_idx)
	clear(&f.l_val)
	clear(&f.u_start)
	clear(&f.u_idx)
	clear(&f.u_val)
	for len(f.act_rows) < k {
		append(&f.act_rows, make([dynamic]LU_Entry, f.act_rows.allocator))
		append(&f.act_cols, make([dynamic]int, f.act_cols.allocator))
	}
	resize(&f.col_count, k)
	resize(&f.row_done, k)
	resize(&f.col_done, k)
	resize(&f.slot, k)
	for i in 0 ..< k {
		clear(&f.act_rows[i])
		clear(&f.act_cols[i])
		f.row_done[i], f.col_done[i], f.slot[i] = false, false, -1
	}
	nnz := 0
	for r, j in f.structs {
		c := f.head[r]
		for p in lp.col_start[c] ..< lp.col_start[c + 1] {
			if i := f.row_pos[lp.col_row[p]]; i >= 0 {
				append(&f.act_rows[i], LU_Entry{j, lp.col_val[p]})
				append(&f.act_cols[j], i)
			}
		}
		nnz += lp.col_start[c + 1] - lp.col_start[c]
	}
	for j in 0 ..< k {
		f.col_count[j] = len(f.act_cols[j])
	}

	// value of row i at column j (the rows are short), and whether it's there
	at :: proc(row: [dynamic]LU_Entry, j: int) -> (f64, bool) {
		for e in row {
			if e.col == j {
				return e.val, true
			}
		}
		return 0, false
	}

	touched := nnz + k
	for _ in 0 ..< k { 	// one pivot per step
		// Markowitz: the sparsest columns first, and in them the entry with
		// the least (row count - 1) * (column count - 1) among those at least
		// LP_PIVOT_THRESHOLD of the column's largest
		cand: [LP_MARKOWITZ_COLUMNS]int
		ncand := 0
		for j in 0 ..< k {
			if f.col_done[j] {
				continue
			}
			// keep the LP_MARKOWITZ_COLUMNS sparsest, by insertion
			if ncand < LP_MARKOWITZ_COLUMNS {
				cand[ncand] = j
				ncand += 1
			} else if f.col_count[j] < f.col_count[cand[ncand - 1]] {
				cand[ncand - 1] = j
			} else {
				continue
			}
			for q := ncand - 1; q > 0 && f.col_count[cand[q]] < f.col_count[cand[q - 1]]; q -= 1 {
				cand[q], cand[q - 1] = cand[q - 1], cand[q]
			}
		}
		touched += k
		pr, pc, pv := -1, -1, 0.0
		best_cost := max(int)
		for j in cand[:ncand] {
			biggest := 0.0
			for i in f.act_cols[j] {
				if !f.row_done[i] {
					if v, ok := at(f.act_rows[i], j); ok {
						biggest = max(biggest, abs(v))
					}
				}
			}
			for i in f.act_cols[j] {
				if f.row_done[i] {
					continue
				}
				v, ok := at(f.act_rows[i], j)
				touched += len(f.act_rows[i])
				if !ok || abs(v) < LP_SINGULAR || abs(v) < LP_PIVOT_THRESHOLD * biggest {
					continue
				}
				cost := (len(f.act_rows[i]) - 1) * (f.col_count[j] - 1)
				if cost < best_cost || cost == best_cost && abs(v) > abs(pv) {
					pr, pc, pv, best_cost = i, j, v, cost
				}
			}
		}
		if pr < 0 {
			lp.work += LP_SPARSE_WORK * touched
			return false // singular
		}
		append(&f.piv_row, pr)
		append(&f.piv_col, pc)
		append(&f.piv_val, pv)
		f.row_done[pr], f.col_done[pc] = true, true

		// U's row: the pivot row, less the pivot
		append(&f.u_start, len(f.u_idx))
		prow := f.act_rows[pr][:]
		for e in prow {
			f.col_count[e.col] -= 1 // row pr leaves the active matrix
			if e.col != pc {
				append(&f.u_idx, e.col)
				append(&f.u_val, e.val)
			}
		}
		// L's column: each active row with an entry in column pc takes
		// mult times the pivot row
		append(&f.l_start, len(f.l_idx))
		for i in f.act_cols[pc] {
			if f.row_done[i] {
				continue
			}
			row := &f.act_rows[i]
			at_pc := -1
			for e, x in row {
				if e.col == pc {
					at_pc = x
					break
				}
			}
			if at_pc < 0 {
				continue // a stale entry: the row's value there cancelled
			}
			mult := row[at_pc].val / pv
			unordered_remove(row, at_pc)
			append(&f.l_idx, i)
			append(&f.l_val, mult)
			for e, x in row {
				f.slot[e.col] = x
			}
			for e in prow {
				if e.col == pc {
					continue
				}
				if x := f.slot[e.col]; x >= 0 {
					row[x].val -= mult * e.val
				} else {
					append(row, LU_Entry{e.col, -mult * e.val}) // fill-in
					append(&f.act_cols[e.col], i)
					f.col_count[e.col] += 1
				}
			}
			for e in row {
				f.slot[e.col] = -1
			}
			touched += 2 * len(row) + len(prow)
		}
	}
	append(&f.l_start, len(f.l_idx))
	append(&f.u_start, len(f.u_idx))
	lp.work += LP_SPARSE_WORK * touched
	return true
}

// lp_ftran solves B z = v: v by row in, z by basis position out, in place.
@(private)
lp_ftran :: proc(lp: ^LP, v: []f64) #no_bounds_check {
	f := &lp.basis
	k := f.k
	b := f.scratch[:] // z_S, by K column
	y := f.scratch2[:] // v_R, by K row, then L^-1 of it
	// K z_S = v_R: first L (each step's multipliers, in order), then U back
	for t in 0 ..< lp.m {
		if i := f.row_pos[t]; i >= 0 {
			y[i] = v[t]
		}
	}
	for s in 0 ..< k {
		yp := y[f.piv_row[s]]
		if yp == 0 {
			continue
		}
		for p in f.l_start[s] ..< f.l_start[s + 1] {
			y[f.l_idx[p]] -= f.l_val[p] * yp
		}
	}
	for s := k - 1; s >= 0; s -= 1 {
		sum := y[f.piv_row[s]]
		for p in f.u_start[s] ..< f.u_start[s + 1] {
			sum -= f.u_val[p] * b[f.u_idx[p]]
		}
		b[f.piv_col[s]] = sum / f.piv_val[s]
	}
	factor := len(f.l_idx) + len(f.u_idx) + k
	// z by basis position, in lp.solve_out: the structural ones are z_S; a
	// slack's is v[t] less the structural columns on its row t
	nnz := 0
	{
		z := lp.solve_out[:lp.m]
		for t in 0 ..< lp.m {
			if r := f.slack_of[t]; r >= 0 {
				z[r] = v[t]
			}
		}
		for r, j in f.structs {
			zj := b[j]
			z[r] = zj
			if zj == 0 {
				continue
			}
			c := f.head[r]
			for p in lp.col_start[c] ..< lp.col_start[c + 1] {
				t := lp.col_row[p]
				if s := f.slack_of[t]; s >= 0 {
					z[s] -= lp.col_val[p] * zj
				}
			}
			nnz += lp.col_start[c + 1] - lp.col_start[c]
		}
		copy(v, z)
	}
	// then the etas, oldest first
	etas := 0
	for e in 0 ..< len(f.eta_r) {
		r := f.eta_r[e]
		zr := v[r] / f.eta_piv[e]
		v[r] = zr
		if zr == 0 {
			continue
		}
		end := f.eta_start[e + 1] if e + 1 < len(f.eta_start) else len(f.eta_idx)
		for p in f.eta_start[e] ..< end {
			v[f.eta_idx[p]] -= f.eta_val[p] * zr
		}
		etas += end - f.eta_start[e]
	}
	lp.work += LP_SPARSE_WORK * (factor + nnz + 2 * lp.m + etas)
}

// lp_btran solves y^T B = c^T: c by basis position in, y by row out, in
// place.
@(private)
lp_btran :: proc(lp: ^LP, c: []f64) #no_bounds_check {
	f := &lp.basis
	k := f.k
	// the etas first, newest first: c^T E for each
	etas := 0
	for e := len(f.eta_r) - 1; e >= 0; e -= 1 {
		r := f.eta_r[e]
		end := f.eta_start[e + 1] if e + 1 < len(f.eta_start) else len(f.eta_idx)
		s := c[r]
		for p in f.eta_start[e] ..< end {
			s -= c[f.eta_idx[p]] * f.eta_val[p]
		}
		c[r] = s / f.eta_piv[e]
		etas += end - f.eta_start[e]
	}
	// rows in T: y[t] = c[slack of t]
	y := lp.solve_out[:lp.m]
	for t in 0 ..< lp.m {
		if r := f.slack_of[t]; r >= 0 {
			y[t] = c[r]
		}
	}
	// K^T y_R = c_S - (the structural columns on the rows in T) . y_T
	a := f.scratch[:]
	nnz := 0
	for r, j in f.structs {
		s := c[r]
		col := f.head[r]
		for p in lp.col_start[col] ..< lp.col_start[col + 1] {
			t := lp.col_row[p]
			if f.slack_of[t] >= 0 {
				s -= lp.col_val[p] * y[t]
			}
		}
		nnz += lp.col_start[col + 1] - lp.col_start[col]
		a[j] = s
	}
	// K^T y_R = a: U^T first, a step at a time in order (each step's value
	// goes to its pivot row), then L^T, the steps in reverse
	yr := f.scratch2[:]
	for s in 0 ..< k {
		t := a[f.piv_col[s]] / f.piv_val[s]
		yr[f.piv_row[s]] = t
		if t == 0 {
			continue
		}
		for p in f.u_start[s] ..< f.u_start[s + 1] {
			a[f.u_idx[p]] -= f.u_val[p] * t
		}
	}
	for s := k - 1; s >= 0; s -= 1 {
		sum := yr[f.piv_row[s]]
		for p in f.l_start[s] ..< f.l_start[s + 1] {
			sum -= f.l_val[p] * yr[f.l_idx[p]]
		}
		yr[f.piv_row[s]] = sum
	}
	for t in 0 ..< lp.m {
		if i := f.row_pos[t]; i >= 0 {
			y[t] = yr[i]
		}
	}
	copy(c, y)
	lp.work += LP_SPARSE_WORK * (len(f.l_idx) + len(f.u_idx) + k + nnz + 2 * lp.m + etas)
}

// lp_eta_push records a pivot: basis position r now holds the column whose
// lp_ftran was w.
@(private)
lp_eta_push :: proc(lp: ^LP, r: int, w: []f64) {
	f := &lp.basis
	append(&f.eta_r, r)
	append(&f.eta_piv, w[r])
	append(&f.eta_start, len(f.eta_idx))
	for v, i in w {
		if i != r && v != 0 {
			append(&f.eta_idx, i)
			append(&f.eta_val, v)
		}
	}
	lp.work += LP_SPARSE_WORK * len(w)
}
