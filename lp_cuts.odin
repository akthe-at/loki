package loki

import "core:math"
import "core:slice"

// The LP suggests which rows to combine and how to translate the columns.
// The aggregation, rounding and substitution of row slacks are all exact.
// At level 0 the column bounds and active row guards hold throughout the
// search, so the resulting rows can stay in the LP across backtracking.
@(private)
LP_CUT_MAX_ATTEMPTS :: 24

@(private)
LP_CUT_MAX_ROWS :: 10

// Together with the multiplier and divisor limits, this keeps sums of
// checked term offsets and slack substitutions within i128.
@(private)
LP_CUT_MAX_TERMS :: 1 << 17

@(private)
LP_CUT_MAX_MULTIPLIER :: 1 << 14

@(private)
LP_Cut_Position :: struct {
	row:   int,
	score: f64,
}

@(private)
LP_Cut_Bound :: struct {
	anchor: int,
	side:   i128,
}

@(private)
LP_Cut_Combination :: struct {
	lhs:       []i128,
	rounded:   []i128,
	bounds:    []LP_Cut_Bound,
	row_rhs:   []i128,
	shifted_b: []i128,
	rhs:       i128,
}

@(private)
lp_cut_round :: proc(s: ^Solver) -> bool {
	lp := &s.lp
	positions := make([dynamic]LP_Cut_Position, 0, lp.m)
	defer delete(positions)
	for col, r in lp.head {
		if col >= lp.n {
			continue
		}
		part := abs(lp.x[col] - math.round(lp.x[col]))
		if part >= 0.01 {
			append(&positions, LP_Cut_Position{r, part * (1 - part) / lp.dse_w[r]})
		}
	}
	lp.work += LP_SPARSE_WORK * lp.m
	if len(positions) == 0 {
		return false
	}
	slice.sort_by(positions[:], proc(a, b: LP_Cut_Position) -> bool {
		return a.score > b.score || a.score == b.score && a.row < b.row
	})
	total := lp.n + lp.m
	cut := LP_Cut_Combination {
		lhs       = make([]i128, total),
		rounded   = make([]i128, lp.n),
		bounds    = make([]LP_Cut_Bound, total),
		row_rhs   = make([]i128, lp.m),
		shifted_b = make([]i128, lp.m),
	}
	defer delete(cut.lhs)
	defer delete(cut.rounded)
	defer delete(cut.bounds)
	defer delete(cut.row_rhs)
	defer delete(cut.shifted_b)

	for col in 0 ..< lp.n {
		lo, hi := lp_col_bounds(s, col)
		cut.bounds[col] = lp_cut_bound(lo, hi, lp.x[col])
	}
	for row, i in s.lp_rows {
		b := row.rhs if lp_row_active(s, row) else row.most
		// Match lp_set_row's slack range using the original integer row.
		hi := max(i128(0), i128(b) - i128(row.least))
		if hi > i128(max(int)) {
			return false
		}
		cut.bounds[lp.n + i] = lp_cut_bound(0, int(hi), lp.x[lp.n + i])
		cut.row_rhs[i] = i128(b)
	}
	lp.work += LP_SPARSE_WORK * total

	first := len(s.lp_waiting)
	for p in positions[:min(len(positions), LP_CUT_MAX_ATTEMPTS)] {
		if lp_interrupt(s) || len(s.lp_waiting) - first >= LP_CUT_MAX_ROWS {
			break
		}
		slice.zero(lp.rho)
		lp.rho[p.row] = 1
		lp_btran(lp, lp.rho)
		if !lp_cut_aggregate(s, &cut) {
			continue
		}
		d := abs(cut.lhs[lp.head[p.row]])
		if d <= 1 || d > i128(1 << 24) {
			continue
		}
		// Try MIR first, with CG as a fallback if it is more effective
		// after substituting out the slacks.
		if !lp_cut_add(s, &cut, d, true) {
			lp_cut_add(s, &cut, d, false)
		}
	}
	return len(s.lp_waiting) != first
}

@(private)
lp_cut_bound :: proc(lo, hi: int, x: f64) -> LP_Cut_Bound {
	if lo == hi {
		return LP_Cut_Bound{lo, 0}
	}
	if abs(x - f64(hi)) < abs(x - f64(lo)) {
		return LP_Cut_Bound{hi, -1}
	}
	return LP_Cut_Bound{lo, 1}
}

// Rounding the inverse row only chooses integer multipliers. Even when they
// are inaccurate the result is an equality in integer variables and slacks.
@(private)
lp_cut_aggregate :: proc(s: ^Solver, cut: ^LP_Cut_Combination) -> bool {
	lp := &s.lp
	scale := lp_cut_scale(lp.rho)
	if scale == 0 {
		return false
	}
	slice.zero(cut.lhs)
	cut.rhs = 0
	terms := 0
	lp.work += LP_SPARSE_WORK * (lp.n + lp.m)
	for row, i in s.lp_rows {
		m := i128(math.round(lp.rho[i] * scale))
		if m == 0 {
			continue
		}
		terms += row.end - row.start + 1
		if terms > LP_CUT_MAX_TERMS {
			return false
		}
		shifted := cut.row_rhs[i]
		for p in row.start ..< row.end {
			col := s.lp_row_cols[p]
			coef := i128(s.lp_row_coefs[p])
			bound := cut.bounds[col]
			offset := coef * i128(bound.anchor)
			if abs(offset) > i128(SUM_LIMIT) {
				return false
			}
			shifted -= offset
			cut.lhs[col] += m * coef * bound.side
		}
		cut.shifted_b[i] = shifted - i128(cut.bounds[lp.n + i].anchor)
		cut.rhs += m * cut.shifted_b[i]
		cut.lhs[lp.n + i] = m
		lp.work += LP_SPARSE_WORK * (row.end - row.start + 1)
	}
	return true
}

@(private)
lp_cut_scale :: proc(mu: []f64) -> f64 {
	biggest: f64
	for x in mu {
		if math.is_nan(x) || math.is_inf(x) {
			return 0
		}
		biggest = max(biggest, abs(x))
	}
	if biggest < LP_PIVOT_TOL {
		return 0
	}
	limit := f64(LP_CUT_MAX_MULTIPLIER) / biggest
	// Small exact multipliers keep residual coefficients small when the
	// inverse row has a simple denominator.
	for d in ([?]f64{1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 60, 120}) {
		if d > limit {
			break
		}
		fits := true
		for x in mu {
			v := d * x
			if abs(v - math.round(v)) > 1e-7 {
				fits = false
				break
			}
		}
		if fits && biggest * d >= 1 {
			return d
		}
	}
	return limit
}

// For z >= 0 integer and a*z <= b, transform each a with a monotone,
// superadditive function. CG uses floor(a/d). With r = b mod d, MIR scales
// the same floor by d-r and preserves any residue above r.
@(private)
lp_cut_round_coef :: proc(a, d, r: i128, mir: bool) -> i128 {
	q := lp_floor_div(a, d)
	if !mir {
		return q
	}
	return q * (d - r) + max(i128(0), a - q * d - r)
}

@(private)
lp_cut_add :: proc(s: ^Solver, cut: ^LP_Cut_Combination, d: i128, mir: bool) -> bool {
	lp := &s.lp
	r := cut.rhs - lp_floor_div(cut.rhs, d) * d
	k := lp_cut_round_coef(cut.rhs, d, r, mir)
	for j in 0 ..< lp.n {
		cut.rounded[j] = lp_cut_round_coef(cut.lhs[j], d, r, mir)
	}
	lp.work += LP_SPARSE_WORK * (lp.n + lp.m)
	for row, i in s.lp_rows {
		side := cut.bounds[lp.n + i].side
		c := lp_cut_round_coef(cut.lhs[lp.n + i] * side, d, r, mir) * side
		if c == 0 {
			continue
		}
		// Replace the rounded slack by its original row expression
		// in the shifted structural columns.
		k -= c * cut.shifted_b[i]
		for p in row.start ..< row.end {
			j := s.lp_row_cols[p]
			cut.rounded[j] -= c * i128(s.lp_row_coefs[p]) * cut.bounds[j].side
		}
		lp.work += LP_SPARSE_WORK * (row.end - row.start + 1)
	}

	g: i128
	for c in cut.rounded {
		g = lp_gcd(g, abs(c))
	}
	g = max(g, 1)
	k = lp_floor_div(k, g)
	over := -f64(k)
	norm: f64
	extent: i128
	for &c, j in cut.rounded {
		if c == 0 {
			continue
		}
		c = c / g * cut.bounds[j].side
		if abs(c) > i128(SUM_LIMIT) {
			return false
		}
		anchor := i128(cut.bounds[j].anchor)
		over += f64(c) * (lp.x[j] - f64(anchor))
		norm += f64(c) * f64(c)
		k += c * anchor
		lo, hi := lp_col_domain(s, j)
		extent += max(abs(c * i128(lo)), abs(c * i128(hi)))
		if extent > i128(SUM_LIMIT) {
			return false
		}
	}
	if extent + abs(k) > i128(SUM_LIMIT) || over <= LP_VIOLATION * max(1, math.sqrt(norm)) {
		return false
	}

	start := len(s.lp_row_cols)
	for c, j in cut.rounded {
		if c != 0 {
			append(&s.lp_row_cols, j)
			append(&s.lp_row_coefs, int(c))
		}
	}
	row := LP_Row {
		start = start,
		end   = len(s.lp_row_cols),
		rhs   = int(k),
	}
	lp_row_range(s, &row)
	append(&s.lp_waiting, row)
	return true
}
