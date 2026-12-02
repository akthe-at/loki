package loki

import "core:math"
import "core:slice"
import "core:time"

// The LP relaxation as a propagator, as CP-SAT's LinearProgrammingConstraint
// does it.
//
// The relaxation has a column for every Boolean and integer variable that
// appears in a linear or integer linear constraint, and a row for each of
// those constraints, written over the columns: a Boolean literal x is the
// column x, and ¬x is 1 - x. A row whose enforcement literals aren't all
// true gets the bound its sum can never pass, so it cuts nothing off.
//
// At each fixpoint of propagate, lp_propagate gives the LP the current
// bounds, and the dual simplex solves it from the last basis. Then nothing
// from the floating-point solution is trusted directly. The row multipliers
// (the duals at an optimum, the proof row when it's infeasible) are scaled
// and rounded to integers >= 0, and the rows are added up with them exactly,
// in i128. That sum is a constraint that holds in every solution, whatever
// the rounding did, and it goes through int_sum_check like any integer
// constraint: if its minimum activity is over k, that's a conflict; if not,
// it tightens bounds (with an objective, that's the objective's lower bound
// and reduced-cost fixing). Its explanations are checked by LOKI_CHECK like
// the others, so floating point never reaches a learned clause.

// LP_CONFLICT is a conflict the LP found, held in Solver.lp_conflict: it is
// built right away, because the solver may backjump before analyzing it.
@(private)
LP_CONFLICT :: Cref(max(u32) - 3)

// LP_ITERATIONS is how many pivots one call of lp_propagate may make.
@(private)
LP_ITERATIONS :: 200

// LP_TIME_SHARE is the most of a solve's time the LP may take: past it,
// lp_propagate skips nodes until the search has caught up. LP_GRACE is time
// it may always use, so a short solve still gets its LP.
@(private)
LP_TIME_SHARE :: 0.3

@(private)
LP_GRACE :: 0.02

// LP_SCALE is roughly how big the smallest multiplier gets once scaled to an
// integer, before lp_derive scales down to fit: about 20 bits of it kept.
@(private)
LP_SCALE :: f64(1 << 20)

// LP_Col is one column of the relaxation: integer variable x, or Boolean
// variable v when x is -1.
@(private)
LP_Col :: struct {
	x: i32,
	v: Var,
}

// LP_Row is one row, exactly: the sum of coefs times columns is at most rhs
// while every enforcement literal is true. least and most are the smallest
// and largest values the sum can take over the variables' domains.
@(private)
LP_Row :: struct {
	start, end:  int, // into lp_row_cols and lp_row_coefs
	rhs:         int,
	least, most: int,
	enforcement: []Literal,
}

// lp_init builds the relaxation if linearization_level asks for one: at
// level 1 (the default) when the formula has integer constraints, which every
// objective is; at level 2 also over sums of Booleans alone. The simplex
// keeps a dense basis inverse, so a big Boolean model (a year of shifts:
// 14,600 columns, 800 rows) pays about 200 ms per solve for little; that's
// why level 1 leaves those out.
@(private)
lp_init :: proc(s: ^Solver) {
	f := s.formula
	switch {
	case s.linearization_level <= 0:
		return
	case s.linearization_level == 1:
		if len(f.int_linears) == 0 {
			return
		}
	case:
		if len(f.linears) + len(f.int_linears) == 0 {
			return
		}
	}
	a := s.allocator
	s.has_lp = true
	s.lp_col_of_var = make([]i32, len(s.values), a)
	s.lp_col_of_int = make([]i32, len(f.int_domains), a)
	slice.fill(s.lp_col_of_var, -1)
	slice.fill(s.lp_col_of_int, -1)
	s.lp_cols = make([dynamic]LP_Col, a)
	s.lp_rows = make([dynamic]LP_Row, a)
	s.lp_row_cols = make([dynamic]int, a)
	s.lp_row_coefs = make([dynamic]int, a)
	s.lp_pool = make([dynamic]Int_Linear, a)
	s.lp_pool_level = make([dynamic]int, a)
	s.lp_conflict = make([dynamic]Literal, a)
	s.lp_touched = make([dynamic]int, a)

	for c in f.linears {
		row := LP_Row {
			start       = len(s.lp_row_cols),
			rhs         = c.k,
			enforcement = c.enforcement,
		}
		for l, i in c.lits {
			lp_add_bool_term(s, l, c.weights[i], &row.rhs)
		}
		row.end = len(s.lp_row_cols)
		append(&s.lp_rows, row)
	}
	for c in f.int_linears {
		row := LP_Row {
			start       = len(s.lp_row_cols),
			rhs         = c.k,
			enforcement = c.enforcement,
		}
		for l, i in c.lits {
			lp_add_bool_term(s, l, c.weights[i], &row.rhs)
		}
		for x, i in c.vars {
			append(&s.lp_row_cols, lp_int_col(s, x))
			append(&s.lp_row_coefs, c.coefs[i])
		}
		row.end = len(s.lp_row_cols)
		append(&s.lp_rows, row)
	}

	// each row's range over the domains, for the bound of a row that's off
	for &row in s.lp_rows {
		least, most: i128
		for p in row.start ..< row.end {
			lo, hi := lp_col_domain(s, s.lp_row_cols[p])
			coef := i128(s.lp_row_coefs[p])
			least += min(coef * i128(lo), coef * i128(hi))
			most += max(coef * i128(lo), coef * i128(hi))
		}
		row.least, row.most = int(least), int(most)
	}

	rows := make([]int, len(s.lp_row_cols))
	vals := make([]f64, len(s.lp_row_cols))
	defer delete(rows)
	defer delete(vals)
	for row, i in s.lp_rows {
		for p in row.start ..< row.end {
			rows[p] = i
			vals[p] = f64(s.lp_row_coefs[p])
		}
	}
	s.lp = lp_make(len(s.lp_rows), len(s.lp_cols), rows, s.lp_row_cols[:], vals, a)
	s.lp_acc = make([]i128, len(s.lp_cols), a)
}

// lp_bool_col and lp_int_col return a variable's column, adding it if it has
// none yet.
@(private)
lp_bool_col :: proc(s: ^Solver, v: Var) -> int {
	if s.lp_col_of_var[v] < 0 {
		s.lp_col_of_var[v] = i32(len(s.lp_cols))
		append(&s.lp_cols, LP_Col{x = -1, v = v})
	}
	return int(s.lp_col_of_var[v])
}

@(private)
lp_int_col :: proc(s: ^Solver, x: Int_Var) -> int {
	if s.lp_col_of_int[x] < 0 {
		s.lp_col_of_int[x] = i32(len(s.lp_cols))
		append(&s.lp_cols, LP_Col{x = i32(x), v = 0})
	}
	return int(s.lp_col_of_int[x])
}

// lp_add_bool_term appends the term w * l to the row being built: w * x, or
// for ¬x, w * (1 - x) = w - w * x, which moves w to rhs.
@(private)
lp_add_bool_term :: proc(s: ^Solver, l: Literal, w: int, rhs: ^int) {
	append(&s.lp_row_cols, lp_bool_col(s, lit_var(l)))
	if lit_is_neg(l) {
		append(&s.lp_row_coefs, -w)
		rhs^ -= w
	} else {
		append(&s.lp_row_coefs, w)
	}
}

// lp_col_domain is column col's range over its whole domain.
@(private)
lp_col_domain :: proc(s: ^Solver, col: int) -> (lo, hi: int) {
	c := s.lp_cols[col]
	if c.x < 0 {
		return 0, 1
	}
	d := s.formula.int_domains[c.x]
	return dom_min(d), dom_max(d)
}

// lp_col_bounds is column col's range now.
@(private)
lp_col_bounds :: proc(s: ^Solver, col: int) -> (lo, hi: int) {
	c := s.lp_cols[col]
	if c.x >= 0 {
		return s.int_lb[c.x], s.int_ub[c.x]
	}
	switch s.values[c.v] {
	case .True:
		return 1, 1
	case .False:
		return 0, 0
	case .Undef:
	}
	return 0, 1
}

@(private)
lp_destroy_state :: proc(s: ^Solver) {
	if !s.has_lp {
		return
	}
	a := s.allocator
	lp_destroy(&s.lp, a)
	delete(s.lp_col_of_var, a)
	delete(s.lp_col_of_int, a)
	delete(s.lp_cols)
	delete(s.lp_rows)
	delete(s.lp_row_cols)
	delete(s.lp_row_coefs)
	lp_pool_pop(s, -1)
	delete(s.lp_pool)
	delete(s.lp_pool_level)
	delete(s.lp_conflict)
	delete(s.lp_touched)
	delete(s.lp_acc, a)
}

// lp_row_active reports whether every enforcement literal of row is true.
@(private)
lp_row_active :: proc(s: ^Solver, row: LP_Row) -> bool {
	for e in row.enforcement {
		if lit_value(s, e) != .True {
			return false
		}
	}
	return true
}

// lp_propagate solves the relaxation at the current bounds and acts on what
// it proves: a conflict (LP_CONFLICT, the clause in s.lp_conflict), or
// tighter bounds, assigned with a derived constraint as their reason. Call it
// at a fixpoint of propagate, so every assigned literal has been processed.
@(private)
lp_propagate :: proc(s: ^Solver) -> Cref {
	lp_dtime := f64(s.lp.work) * LP_WORK_SECONDS
	if lp_dtime > LP_GRACE && lp_dtime > LP_TIME_SHARE * deterministic_time(s) {
		return NO_REASON // over budget: let the search catch up
	}
	t0 := time.tick_now()
	defer s.lp_time += time.tick_since(t0)
	lp := &s.lp
	n := len(s.lp_cols)
	for col in 0 ..< n {
		lo, hi := lp_col_bounds(s, col)
		lp.lo[col], lp.hi[col] = f64(lo), f64(hi)
		lp.cost[col] = 0
	}
	if s.lp_objective >= 0 && s.lp_col_of_int[s.lp_objective] >= 0 {
		lp.cost[s.lp_col_of_int[s.lp_objective]] = 1
	}
	for row, i in s.lp_rows {
		b := row.rhs if lp_row_active(s, row) else row.most
		lp.b[i] = f64(b)
		lp.lo[n + i] = 0
		lp.hi[n + i] = f64(max(0, b - row.least))
	}

	s.lp_calls += 1
	status := lp_solve(lp, LP_ITERATIONS)
	s.lp_has_solution = status == .Optimal // its values guide the next integer decision
	switch status {
	case .Iteration_Limit:
		return NO_REASON
	case .Infeasible:
		// The proof row with one of its signs: try both.
		for sign in ([2]f64{1, -1}) {
			for i in 0 ..< lp.m {
				lp.y[i] = max(0, sign * lp.rho[i])
			}
			if confl := lp_derive(s, lp.y); confl != NO_REASON {
				return confl
			}
		}
		return NO_REASON
	case .Optimal:
		if s.lp_objective < 0 {
			return NO_REASON // no objective: an optimum proves nothing
		}
		for i in 0 ..< lp.m {
			lp.y[i] = max(0, -lp.y[i]) // a <= row's multiplier is minus its dual
		}
		return lp_derive(s, lp.y)
	}
	return NO_REASON
}

// lp_derive adds up the rows with the multipliers mu (>= 0), scaled and
// rounded to integers, exactly, and propagates the result: a conflict comes
// back as LP_CONFLICT; tighter bounds are assigned with the result, kept in
// lp_pool, as their reason.
@(private)
lp_derive :: proc(s: ^Solver, mu: []f64) -> Cref {
	most: f64
	for v in mu {
		most = max(most, v)
	}
	if most <= 1e-12 {
		return NO_REASON
	}
	// Start where the smallest multiplier that matters still gets ~20 bits:
	// rows with big coefficients often get tiny multipliers, and rounding
	// them to 0 would drop exactly the rows the bound depends on. Then halve
	// until the sum fits, so the largest scale that fits is the one used.
	least := most
	for v in mu {
		if v > most * 1e-12 {
			least = min(least, v)
		}
	}
	scale := LP_SCALE / least
	for scale * most >= 1 {
		c, ok := lp_combine(s, mu, scale)
		if ok {
			return lp_use(s, &c)
		}
		scale /= 2 // too big to fit: fewer digits of the multipliers
	}
	return NO_REASON
}

// lp_combine builds the integer sum of the rows with multipliers round(mu *
// scale), as a normalized Int_Linear in s.allocator's memory. A row that is
// on brings its enforcement literals; one that is off is used as "sum <= its
// largest value", which always holds. It reports false if the numbers don't
// fit the propagator's arithmetic (see int_sum_fits), and then frees what it
// made.
@(private)
lp_combine :: proc(s: ^Solver, mu: []f64, scale: f64) -> (c: Int_Linear, ok: bool) {
	acc := s.lp_acc
	clear(&s.lp_touched)
	k: i128
	enforcement := make([dynamic]Literal, s.allocator)
	for row, i in s.lp_rows {
		m := i128(math.round(mu[i] * scale))
		if m <= 0 {
			continue
		}
		if lp_row_active(s, row) {
			k += m * i128(row.rhs)
			append(&enforcement, ..row.enforcement)
		} else {
			k += m * i128(row.most)
		}
		for p in row.start ..< row.end {
			col := s.lp_row_cols[p]
			if acc[col] == 0 {
				append(&s.lp_touched, col)
			}
			acc[col] += m * i128(s.lp_row_coefs[p])
		}
	}

	// Chvatal-Gomory rounding: every column is an integer, so dividing by the
	// coefficients' gcd and rounding k down keeps every solution.
	g: i128
	for col in s.lp_touched {
		g = lp_gcd(g, abs(acc[col]))
	}
	if g > 1 {
		for col in s.lp_touched {
			acc[col] /= g
		}
		k = lp_floor_div(k, g)
	}

	// fits? the same rule as int_sum_fits, over the domains, in i128
	limit := i128(SUM_LIMIT)
	constant, spread: i128
	ok = abs(k) <= limit
	for col in s.lp_touched {
		coef := acc[col]
		lo, hi := lp_col_domain(s, col)
		constant += coef * i128(lo)
		spread += abs(coef) * i128(hi - lo)
		ok &&= abs(coef) <= limit && abs(constant) <= limit
	}
	ok &&= spread + abs(k - constant) <= limit
	if !ok {
		for col in s.lp_touched {
			acc[col] = 0
		}
		delete(enforcement)
		return {}, false
	}

	// normalize: Boolean terms on literals with weights > 0, largest first
	bools := make([dynamic]Linear_Term, 0, len(s.lp_touched), s.allocator)
	defer delete(bools)
	vars := make([dynamic]Int_Var, s.allocator)
	coefs := make([dynamic]int, s.allocator)
	for col in s.lp_touched {
		coef := int(acc[col])
		acc[col] = 0
		if coef == 0 {
			continue
		}
		lc := s.lp_cols[col]
		if lc.x >= 0 {
			append(&vars, Int_Var(lc.x))
			append(&coefs, coef)
		} else if coef > 0 {
			append(&bools, Linear_Term{lit_pos(lc.v), coef})
		} else {
			// coef * x = coef + (-coef) * ¬x
			append(&bools, Linear_Term{lit_not(lit_pos(lc.v)), -coef})
			k -= i128(coef)
		}
	}
	slice.stable_sort_by(bools[:], proc(a, b: Linear_Term) -> bool {return a.weight > b.weight})
	c.lits = make([]Literal, len(bools), s.allocator)
	c.weights = make([]int, len(bools), s.allocator)
	for t, i in bools {
		c.lits[i], c.weights[i] = t.lit, t.weight
	}
	c.vars = vars[:]
	c.coefs = coefs[:]
	c.k = int(k)
	slice.sort(enforcement[:])
	c.enforcement = slice.unique(enforcement[:])
	return c, true
}

@(private)
lp_gcd :: proc(a, b: i128) -> i128 {
	a, b := a, b
	for b != 0 {
		a, b = b, a % b
	}
	return a
}

// lp_floor_div is a / b rounded down, for b > 0.
@(private)
lp_floor_div :: proc(a, b: i128) -> i128 {
	q := a / b
	if a % b != 0 && a < 0 {
		q -= 1
	}
	return q
}

// lp_use propagates derived constraint c at the current bounds. If c is
// broken, the conflict clause goes into s.lp_conflict; if it tightens
// anything, c joins lp_pool, where it stays until the search backtracks past
// this level. Otherwise c is freed.
@(private)
lp_use :: proc(s: ^Solver, c: ^Int_Linear) -> Cref {
	// lp_combine checked c against the domains, so these fit an int; i128
	// keeps each product safe on the way.
	minact, max_range: i128
	for l, i in c.lits {
		if lit_value(s, l) == .True {
			minact += i128(c.weights[i])
		}
	}
	for x, i in c.vars {
		coef := i128(c.coefs[i])
		lb, ub := i128(s.int_lb[x]), i128(s.int_ub[x])
		minact += coef * (lb if coef > 0 else ub)
		max_range = max(max_range, abs(coef) * (ub - lb))
	}

	con := u32(len(s.formula.int_linears) + len(s.lp_pool))
	assert(int(con) < MAX_INT_LINEARS, "loki: too many integer constraints from the LP")
	append(&s.lp_pool, c^)
	append(&s.lp_pool_level, decision_level(s))
	trail_len := len(s.trail)
	confl := int_sum_check(
		s,
		&s.lp_pool[len(s.lp_pool) - 1],
		c.k - int(minact),
		int(max_range),
		int_reason(con),
	)
	if confl != NO_REASON {
		// Explain it now, with every bound it used, then let it go: the
		// solver may backjump below this level before analyzing.
		lits := int_linear_explain(s, con, NO_LITERAL, len(s.trail))
		clear(&s.lp_conflict)
		append(&s.lp_conflict, ..lits)
		s.lp_prunes += 1
		lp_pool_pop(s, len(s.lp_pool) - 1)
		return LP_CONFLICT
	}
	if len(s.trail) == trail_len {
		lp_pool_pop(s, len(s.lp_pool) - 1)
	} else {
		s.lp_prunes += 1
	}
	return NO_REASON
}

// lp_conflict_backjump prepares the LP's conflict for analyze. Its clause
// can lie entirely below the current level (the LP may not have run, or not
// finished, where the bounds it used were set), and analyze needs a literal at
// the current level, so it backtracks to the level of the clause's last one.
@(private)
lp_conflict_backjump :: proc(s: ^Solver) {
	top := 0
	for l in s.lp_conflict {
		top = max(top, s.levels[lit_var(l)])
	}
	if top < decision_level(s) {
		backtrack(s, top)
	}
}

// lp_pool_pop frees the pool's derived constraints from index from on.
@(private)
lp_pool_pop :: proc(s: ^Solver, from: int) {
	first := max(from, 0)
	for i in first ..< len(s.lp_pool) {
		c := s.lp_pool[i]
		delete(c.lits, s.allocator)
		delete(c.weights, s.allocator)
		delete(c.vars, s.allocator)
		delete(c.coefs, s.allocator)
		delete(c.enforcement, s.allocator)
	}
	resize(&s.lp_pool, first)
	resize(&s.lp_pool_level, first)
}

// lp_backtrack drops the derived constraints made above level: the literals
// they were reasons for are unassigned now.
@(private)
lp_backtrack :: proc(s: ^Solver, level: int) {
	i := len(s.lp_pool)
	for i > 0 && s.lp_pool_level[i - 1] > level {
		i -= 1
	}
	lp_pool_pop(s, i)
}
