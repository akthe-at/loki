package loki

import "core:math"
import "core:slice"
import "core:time"

// The LP relaxation as a propagator, as CP-SAT's LinearProgrammingConstraint
// does it.
//
// The relaxation has a column for every Boolean and integer variable that
// appears in one of its rows, and a row for each constraint it has taken in
// (see lp_init for which, and when), written over the columns: a Boolean
// literal x is the column x, and ¬x is 1 - x. A row whose enforcement literals aren't all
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

// LP_ITERATIONS is how many pivots one call of lp_propagate may make, and
// LP_ROOT_ITERATIONS how many at level 0, where what the LP proves holds for
// the whole search (CP-SAT's root_lp_iterations).
@(private)
LP_ITERATIONS :: 200

@(private)
LP_ROOT_ITERATIONS :: 2000

// LP_Root_Policy is how the LP is run at level 0, where what it proves holds
// for the whole search.
//
// .Capped (the default): like anywhere else, with waiting rows added as the
// LP breaks them, but up to LP_ROOT_ITERATIONS pivots a call.
//
// .Full: every waiting row joins the LP at the first level-0 call (adding
// them in batches, re-solving after each, takes two to three times the
// pivots), and the root gets an allowance of deterministic time instead of a
// pivot cap, across as many level-0 calls as it takes (see lp_root_allowance).
// That work is LP work like any other: it counts against LP_TIME_SHARE, so
// later LP calls wait until the search has caught up. Once it's spent, level
// 0 is like any other node.
//
// .Full_Guided: .Full, and Booleans tried at the LP's values (lp_phase). A
// tight LP at the root and its values to steer by go together: either alone
// did little on a rotation where both found and proved the optimum.
LP_Root_Policy :: enum {
	Capped,
	Full,
	Full_Guided,
}

// An explicit linearization level takes precedence over Adaptive.
LP_Bounds :: enum {
	Default,
	Clauses, // add disjunctions as waiting rows at level 1
	Adaptive, // eager for unequal Boolean weights, lazy with a refresh for ranked goals
}

@(private)
lp_configure_bounds :: proc(s: ^Solver, search: ^Search, bounds: []Goal_Bound) {
	s.lp_clauses = search.lp_bounds == .Clauses
	if level, ok := search.linearization_level.?; ok {
		s.linearization_level = level
	} else if search.lp_bounds == .Adaptive {
		if len(bounds) == 1 && bounds[0].weighted_bool {
			s.linearization_level = 2
			s.lp_clauses = true
		} else if len(bounds) > 1 {
			s.lp_clauses = true
		}
	}
}

// LP_ROOT_WORK is the most deterministic time the .Full root policies give
// the LP at level 0, and LP_ROOT_SHARE the most of the solve's deterministic
// budget: the LP's whole share, spent up front (see lp_root_allowance).
@(private)
LP_ROOT_WORK :: 12.0

@(private)
LP_ROOT_SHARE :: LP_TIME_SHARE

// LP_TIME_SHARE is the most of the solver's deterministic time the LP may
// take: past it, lp_propagate skips nodes until the search has caught up.
// LP_GRACE is deterministic time it may always use, so a short solve still
// gets its LP.
@(private)
LP_TIME_SHARE :: 0.3

@(private)
LP_GRACE :: 0.02

@(private)
LP_REFRESH_WORK :: 0.05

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
// objective is; at level 2 also over sums of Booleans alone. A big Boolean
// model (a year of shifts: 14,600 columns, 800 rows) pays a lot per solve for
// little; that's why level 1 leaves those out.
//
// The integer constraints are rows from the start. The rest wait in
// lp_waiting until the LP's solution breaks them (lp_add_violated), as
// CP-SAT's lazy constraints do: most never get in, and the basis stays
// small. At level 1 those are the sums of Booleans and the at-most-one groups
// the binary clauses make (see find_cliques); at level 2 the sums of Booleans
// are rows from the start, and every other clause waits too.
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
		if len(f.linears) + len(f.int_linears) == 0 && len(f.clauses) == 0 {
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
	s.lp_waiting = make([dynamic]LP_Row, a)
	s.lp_row_cols = make([dynamic]int, a)
	s.lp_row_coefs = make([dynamic]int, a)
	s.lp_pool = make([dynamic]Int_Linear, a)
	s.lp_pool_level = make([dynamic]int, a)
	s.lp_conflict = make([dynamic]Literal, a)
	s.lp_touched = make([dynamic]int, a)
	s.lp_violated = make([dynamic]LP_Violated, a)
	level2 := s.linearization_level >= 2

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
		append(&s.lp_rows if level2 else &s.lp_waiting, row)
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

	// at-most-one groups: sum of the literals <= 1
	cliques, clique_work := find_cliques(f, a)
	defer cliques_destroy(&cliques)
	s.search_work += clique_work
	for i in 0 ..< len(cliques.start) - 1 {
		row := LP_Row {
			start = len(s.lp_row_cols),
			rhs   = 1,
		}
		for l in cliques.lits[cliques.start[i]:cliques.start[i + 1]] {
			lp_add_bool_term(s, l, 1, &row.rhs)
		}
		row.end = len(s.lp_row_cols)
		append(&s.lp_waiting, row)
	}
	if level2 || (s.lp_clauses && cliques.has_long) {
		before := len(s.lp_waiting)
		lp_add_clauses(s, cliques.covered, s.lp_clauses)
		s.lp_extra_rows = !level2 && len(s.lp_waiting) > before
	}

	// each row's range over the domains, for the bound of a row that's off
	for &row in s.lp_rows {
		lp_row_range(s, &row)
	}
	for &row in s.lp_waiting {
		lp_row_range(s, &row)
	}

	rows := make([]int, len(s.lp_row_cols))
	cols := make([]int, len(s.lp_row_cols))
	vals := make([]f64, len(s.lp_row_cols))
	defer delete(rows)
	defer delete(cols)
	defer delete(vals)
	nnz := 0
	for row, i in s.lp_rows {
		for p in row.start ..< row.end {
			rows[nnz] = i
			vals[nnz] = f64(s.lp_row_coefs[p])
			cols[nnz] = s.lp_row_cols[p]
			nnz += 1
		}
	}
	s.lp = lp_make(len(s.lp_rows), len(s.lp_cols), rows[:nnz], cols[:nnz], vals[:nnz], a)
	s.lp_acc = make([]i128, len(s.lp_cols), a)
	s.lp_marked = make([]bool, len(s.lp_cols), a)
}

// A disjunction gives -sum(literals) <= -1. The signed stamp records
// each variable's polarity so duplicates and tautologies take linear work.
// Charge the opt-in setup while preserving explicit level 2's work scale.
@(private)
lp_add_clauses :: proc(s: ^Solver, covered: []bool, extra: bool) {
	seen := make([]int, len(s.values))
	defer delete(seen)
	if extra {s.search_work += len(seen)}
	clause: for c, ci in s.formula.clauses {
		if extra {
			s.search_work += 1
			if s.limits_armed && ci % PROPAGATE_CHECK == 0 && limit_reached(s) {return}
		}
		if covered[ci] || len(c) < 2 {continue}
		if extra {s.search_work += len(c)}
		for l in c {
			v := lit_var(l)
			stamp := -(ci + 1) if lit_is_neg(l) else ci + 1
			if seen[v] == -stamp {continue clause}
			seen[v] = stamp
		}
		row := LP_Row {
			start = len(s.lp_row_cols),
			rhs   = -1,
		}
		for l in c {
			v := lit_var(l)
			if seen[v] == 0 {continue}
			seen[v] = 0
			lp_add_bool_term(s, l, -1, &row.rhs)
		}
		row.end = len(s.lp_row_cols)
		if extra {s.search_work += len(c) + row.end - row.start}
		append(&s.lp_waiting, row)
	}
}

// lp_row_range sets row's least and most: the smallest and largest values
// its sum takes over the domains.
@(private)
lp_row_range :: proc(s: ^Solver, row: ^LP_Row) {
	least, most: i128
	for p in row.start ..< row.end {
		lo, hi := lp_col_domain(s, s.lp_row_cols[p])
		coef := i128(s.lp_row_coefs[p])
		least += min(coef * i128(lo), coef * i128(hi))
		most += max(coef * i128(lo), coef * i128(hi))
	}
	row.least, row.most = int(least), int(most)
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
	delete(s.lp_waiting)
	delete(s.lp_violated)
	delete(s.lp_row_cols)
	delete(s.lp_row_coefs)
	lp_pool_pop(s, -1)
	delete(s.lp_pool)
	delete(s.lp_pool_level)
	delete(s.lp_conflict)
	delete(s.lp_touched)
	delete(s.lp_acc, a)
	delete(s.lp_marked, a)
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
	refresh := s.lp_refresh
	s.lp_refresh = false
	if s.lp_branch {
		if !refresh {return NO_REASON}
		s.lp_branch_next = -1
	}
	lp_dtime := f64(s.lp.work) * LP_WORK_SECONDS
	if !refresh && lp_dtime > LP_GRACE && lp_dtime > LP_TIME_SHARE * deterministic_time(s) {
		return NO_REASON // over budget: let the search catch up
	}
	t0 := time.tick_now()
	before_work := deterministic_time(s)
	defer {
		elapsed := time.tick_since(t0)
		s.lp_time += elapsed
		if decision_level(s) == 0 {
			s.lp_stats.root_time += elapsed
			s.lp_stats.root_work += deterministic_time(s) - before_work
		}
	}
	lp := &s.lp
	full_root := s.lp_root != .Capped && decision_level(s) == 0
	if full_root && !s.lp_root_loaded {
		s.lp_root_allowance = lp_root_allowance(s)
		lp_load_waiting(s)
		s.lp_root_loaded = true
	}
	root_work := lp.work
	n := len(s.lp_cols)
	for col in 0 ..< n {
		lo, hi := lp_col_bounds(s, col)
		lp.lo[col], lp.hi[col] = f64(lo), f64(hi)
		lp.cost[col] = 0
	}
	if s.lp_objective >= 0 && s.lp_col_of_int[s.lp_objective] >= 0 {
		lp.cost[s.lp_col_of_int[s.lp_objective]] = 1
	}
	for _, i in s.lp_rows {
		lp_set_row(s, i)
	}

	s.lp_calls += 1
	root := decision_level(s) == 0
	before_prunes := s.lp_prunes
	defer if root {
		s.lp_stats.root_calls += 1
		s.lp_stats.root_rows, s.lp_stats.root_waiting = len(s.lp_rows), len(s.lp_waiting)
		s.lp_stats.root_prunes += s.lp_prunes - before_prunes
	}
	lp.work += LP_SPARSE_WORK * (n + len(s.lp_rows)) // setting the bounds above
	// Solve; then, at an optimum, add the waiting rows it breaks and go on
	// from the same basis while the pivot and search budgets allow it. Once
	// the level-2 root has settled, try one round of integer cuts.
	status: LP_Status
	left := LP_ITERATIONS
	s.lp_root_end = 0
	if decision_level(s) == 0 {
		if s.lp_root == .Capped {
			left = LP_ROOT_ITERATIONS
		} else if allowance := s.lp_root_allowance - s.lp_root_spent; allowance >= 1 {
			left = max(int) // the work allowance stops it instead
			s.lp_root_end = lp.work + allowance
		}
	}
	// Give a newly pinned objective one bounded solve under its assumptions.
	// During fractional branching, cap each refresh as well as the entire run.
	if s.lp_branch {
		left = max(int)
		s.lp_root_end = lp.work + int(math.floor(f64(0.1) / LP_WORK_SECONDS))
	} else if refresh && !root {
		left = max(int)
		s.lp_root_end = lp.work + int(math.floor(LP_REFRESH_WORK / LP_WORK_SECONDS))
	}
	defer s.lp_root_end = 0
	lp.interrupt = lp_interrupt if s.limits_armed || s.lp_root_end > 0 else nil
	lp.interrupt_data = s
	for {
		before := lp.iterations
		status = lp_solve(lp, left)
		left -= lp.iterations - before
		if status != .Optimal || left <= 0 || s.limits_armed && limit_reached(s) {
			break
		}
		if lp_add_violated(s) {
			continue
		}
		if s.linearization_level >= 2 && decision_level(s) == 0 && !s.lp_cut_round_done {
			s.lp_cut_round_done = true
			if lp_cut_round(s) && lp_add_violated(s) {
				continue
			}
		}
		break
	}
	if full_root {
		s.lp_root_spent += lp.work - root_work
	}
	s.lp_has_solution = status == .Optimal // its values guide the next integer decision
	if s.check_rounding && s.lp_has_solution {initial_rounding(s)}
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

// lp_set_row sets row i's b and slack bounds in the LP: the row's own bound
// while it's on, the largest value its sum can take while it's off.
@(private)
lp_set_row :: proc(s: ^Solver, i: int) {
	row := s.lp_rows[i]
	n := s.lp.n
	b := row.rhs if lp_row_active(s, row) else row.most
	s.lp.b[i] = f64(b)
	s.lp.lo[n + i] = 0
	s.lp.hi[n + i] = f64(max(0, b - row.least))
}

// LP_ADD_ROWS is the most waiting rows one round of lp_add_violated adds.
@(private)
LP_ADD_ROWS :: 64

// LP_VIOLATION is how far past its bound a waiting row must be, at the LP's
// solution, to be added.
@(private)
LP_VIOLATION :: 1e-6

// LP_Violated is a waiting row the LP's solution breaks, and by how much: the
// violation over the length of the row's coefficients (how far the solution
// is from the row's hyperplane, CP-SAT's efficacy).
@(private)
LP_Violated :: struct {
	index:    int, // into lp_waiting
	efficacy: f64,
}

// lp_add_violated moves the waiting rows the LP's current solution breaks
// most, up to LP_ADD_ROWS of them, into the LP, and reports whether it moved
// any. Only rows that are on can be broken: an off row's bound is the
// largest value its sum can take.
@(private)
lp_add_violated :: proc(s: ^Solver) -> bool {
	lp := &s.lp
	clear(&s.lp_violated)
	scanned := 0
	for row, i in s.lp_waiting {
		scanned += row.end - row.start
		activity, norm: f64
		for p in row.start ..< row.end {
			coef := f64(s.lp_row_coefs[p])
			activity += coef * lp.x[s.lp_row_cols[p]]
			norm += coef * coef
		}
		over := activity - f64(row.rhs)
		if over > LP_VIOLATION && lp_row_active(s, row) {
			append(&s.lp_violated, LP_Violated{i, over / math.sqrt(norm)})
		}
	}
	lp.work += LP_SPARSE_WORK * scanned
	if len(s.lp_violated) == 0 {
		return false
	}
	slice.sort_by(s.lp_violated[:], proc(a, b: LP_Violated) -> bool {
		return a.efficacy > b.efficacy || a.efficacy == b.efficacy && a.index < b.index
	})
	chosen := s.lp_violated[:min(len(s.lp_violated), LP_ADD_ROWS)]

	rows, cols: [dynamic]int
	vals: [dynamic]f64
	defer delete(rows)
	defer delete(cols)
	defer delete(vals)
	first := len(s.lp_rows)
	for v, k in chosen {
		row := s.lp_waiting[v.index]
		for p in row.start ..< row.end {
			append(&rows, k)
			append(&cols, s.lp_row_cols[p])
			append(&vals, f64(s.lp_row_coefs[p]))
		}
		append(&s.lp_rows, row)
	}
	lp_add_rows(lp, len(chosen), rows[:], cols[:], vals[:], s.allocator)
	for i in first ..< len(s.lp_rows) {
		lp_set_row(s, i)
	}
	// out of the waiting list, last index first so the others stay put
	slice.sort_by(chosen, proc(a, b: LP_Violated) -> bool {return a.index > b.index})
	for v in chosen {
		unordered_remove(&s.lp_waiting, v.index)
	}
	s.lp_rows_added += len(chosen)
	return true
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
			// Marked, not "acc[col] == 0": a sum can cancel to 0 and come
			// back, and a column listed twice would be divided by the gcd
			// twice below.
			if !s.lp_marked[col] {
				s.lp_marked[col] = true
				append(&s.lp_touched, col)
			}
			acc[col] += m * i128(s.lp_row_coefs[p])
		}
	}
	for col in s.lp_touched {
		s.lp_marked[col] = false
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

// lp_interrupt stops the simplex at the search's limits (see limit_reached).
@(private)
lp_interrupt :: proc(data: rawptr) -> bool {
	s := (^Solver)(data)
	if s.lp_root_end > 0 && s.lp.work >= s.lp_root_end {
		return true // this call has spent its allowance
	}
	return s.limits_armed && limit_reached(s)
}

// lp_root_allowance is the LP work the .Full root policies allow at level 0,
// over all its calls, fixed at the first: LP_ROOT_SHARE of the deterministic
// budget the solve has left then, and at most LP_ROOT_WORK, which is also the
// allowance when there's no budget.
//
// A root LP that reaches its optimum is worth a lot (on the rotation models
// measured it takes under 1 unit and certifies their bound), but one that
// doesn't proves nothing, and a slow one could take a whole short budget (a
// year of shifts at level 2 once ran for over 150 units without getting
// there; it takes 1 now). The share keeps that from happening: the search
// keeps at least 70% of the budget, enough to find a solution. The price is
// that under about 3 units, the rotations' roots don't get what they need.
// LP_ROOT_WORK keeps a long budget from going the same way.
@(private)
lp_root_allowance :: proc(s: ^Solver) -> int {
	units := LP_ROOT_WORK
	if s.work_end > 0 {
		units = min(units, LP_ROOT_SHARE * max(0, s.work_end - deterministic_time(s)))
	}
	return int(units / LP_WORK_SECONDS)
}

// lp_load_waiting moves every waiting row into the LP, for the .Full root
// policies.
@(private)
lp_load_waiting :: proc(s: ^Solver) {
	if len(s.lp_waiting) == 0 {
		return
	}
	rows, cols: [dynamic]int
	vals: [dynamic]f64
	defer delete(rows)
	defer delete(cols)
	defer delete(vals)
	first := len(s.lp_rows)
	for row, k in s.lp_waiting {
		for p in row.start ..< row.end {
			append(&rows, k)
			append(&cols, s.lp_row_cols[p])
			append(&vals, f64(s.lp_row_coefs[p]))
		}
		append(&s.lp_rows, row)
	}
	lp_add_rows(&s.lp, len(s.lp_waiting), rows[:], cols[:], vals[:], s.allocator)
	for i in first ..< len(s.lp_rows) {
		lp_set_row(s, i)
	}
	s.lp_rows_added += len(s.lp_waiting)
	clear(&s.lp_waiting)
}
