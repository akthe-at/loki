package loki

import "core:math"
import "core:time"

// Private benchmark build only. A bounded dual simplex tree for small
// pseudo-Boolean OPBs. The ordinary model solver and Search API are unchanged.
when #config(LOKI_EXPERIMENTAL_PB, false) {
	@(private)
	PB_Tree :: struct {
		lp:        LP,
		start:     time.Tick,
		search:    ^Search,
		f:         Formula,
		goal:      Goal,
		best:      []bool,
		bits:      [128]bool,
		cost:      int,
		objective: [128]int,
		constant:  int,
		rhs:       [256]int,
	}

	@(private)
	pb_interrupt :: proc(data: rawptr) -> bool {
		t := (^PB_Tree)(data)
		return time.tick_since(t.start) >= t.search.time_limit
	}

	@(private)
	pb_candidate :: proc(t: ^PB_Tree) {
		bits := t.bits[:t.lp.n]
		cost := goal_cost(t.goal, Snapshot{bools = bits})
		if cost >= t.cost || !formula_satisfied(t.f, bits) {return}
		if t.best == nil {
			t.best = make([]bool, len(bits))
			t.search.first_incumbent_time = time.tick_since(t.start)
		}
		copy(t.best, bits)
		t.cost = cost
		t.search.solutions += 1
		if t.search.on_solution != nil {t.search.on_solution(t.search.data, []int{cost})}
	}

	@(private)
	// A*x + slack = rhs. Add a multiple of each equality to either zero
	// (Farkas) or cost - incumbent + 1. Minimize the result over the current
	// Boolean and slack boxes. A strictly positive minimum rules out feasibility
	// or strict improvement respectively. Arbitrary signed multipliers are safe.
	// Only exactly representable integers enter the proof from the LP matrix
	// and domain endpoints. With <=256 rows of <=128 terms of magnitude <=1e6,
	// prices below 2^37 and objective span <= SUM_LIMIT/4, i128 suffices.
	pb_cut :: proc(t: ^PB_Tree, mu: []f64, sign: f64, farkas: bool) -> bool {
		lp := &t.lp
		scale :: 65536
		v: [128]i128
		b: i128
		if !farkas {
			if t.best == nil {return false}
			b = (i128(t.constant) - i128(t.cost) + 1) * scale
			for j in 0 ..< lp.n {v[j] = i128(t.objective[j]) * scale}
		}
		for a, i in mu[:lp.m] {
			w := sign * a
			if w == 0 || !(math.abs(w) < 1e6) {continue}
			y := i128(math.round(w * scale))
			slack := lp.lo[lp.n + i] if y > 0 else lp.hi[lp.n + i]
			b += y * (i128(int(slack)) - i128(t.rhs[i]))
			for k in lp.row_start[i] ..< lp.row_start[i + 1] {
				v[lp.row_col[k]] += y * i128(int(lp.row_val[k]))
			}
		}
		for a, j in v[:lp.n] {
			if lp.lo[j] == 1 || a < 0 && lp.hi[j] == 1 {b += a}
		}
		return b > 0
	}

	@(private)
	// Children reuse the current basis. A timeout or unfinished child never
	// certifies its parent. At a Boolean leaf the original formula check alone
	// suffices, even if the rounded suggestion belongs to a different slack box.
	pb_visit :: proc(t: ^PB_Tree, depth: int) -> bool {
		if pb_interrupt(t) {return false}
		lp := &t.lp
		begin := time.tick_now()
		status := lp_solve(lp, 1000)
		elapsed := time.tick_since(begin)
		t.search.lp_time += elapsed
		if depth == 0 {
			t.search.lp_stats.root_time = elapsed
			t.search.lp_stats.root_calls = 1
			t.search.lp_stats.root_work = f64(lp.work) * LP_WORK_SECONDS
			t.search.lp_stats.root_rows = lp.m
		}
		if pb_interrupt(t) {return false}
		if status == .Infeasible {
			if pb_cut(t, lp.rho, 1, true) || pb_cut(t, lp.rho, -1, true) {return true}
		}
		split := -1
		best := -1.0
		for x, j in lp.x[:lp.n] {
			if lp.lo[j] == lp.hi[j] {t.bits[j] = lp.lo[j] == 1; continue}
			t.bits[j] = x >= 0.5
			fraction := min(x, 1 - x)
			if split < 0 || fraction > best {best = fraction; split = j}
		}
		pb_candidate(t)
		if split < 0 || pb_cut(t, lp.y, -1, false) {return true}
		// Each slack is integral because its row and all original variables
		// are integral. Prefer a fractional row activity to a fractional bit.
		// Limit recursive slack splits, then finish by branching on Booleans.
		if status == .Optimal && depth < 128 {
			for x, i in lp.x[lp.n:] {
				j := lp.n + i
				if !(x > lp.lo[j] && x < lp.hi[j]) {continue}
				f := x - math.floor(x)
				if min(f, 1 - f) < 1e-5 {continue}
				score := 1 + min(f, 1 - f)
				if score > best {split = j; best = score}
			}
		}
		t.search.decisions += 1
		if split >= lp.n {
			lo, hi := lp.lo[split], lp.hi[split]
			floor := math.floor(lp.x[split])
			lp.hi[split] = floor
			if !pb_visit(t, depth + 1) {return false}
			lp.lo[split], lp.hi[split] = floor + 1, hi
			if !pb_visit(t, depth + 1) {return false}
			lp.lo[split] = lo
			return true
		}
		first := 1.0 if t.bits[split] else 0.0
		for value in ([2]f64{first, 1 - first}) {
			lp.lo[split], lp.hi[split] = value, value
			if !pb_visit(t, depth + 1) {return false}
		}
		lp.lo[split], lp.hi[split] = 0, 1
		return true
	}

	// Called only by the OPB benchmark adapter with a fresh wall-limited
	// Search. Keep every constraint, including clauses extracted by the parser.
	experimental_pb :: proc(m: ^Model, goal: Goal, s: ^Search) -> (Result, int, []bool) {
		t := PB_Tree {
			start  = time.tick_now(),
			search = s,
			f      = m.formula,
			goal   = goal,
			cost   = max(int),
		}
		n := int(t.f.num_vars)
		nr := len(t.f.linears) + len(t.f.clauses)
		assert(len(m.ints) == 0 && len(m.rules) == 0 && len(goal.vars) == 0)
		assert(s.time_limit > 0 && s.max_deterministic_time == 0)
		if n < 1 || n > len(t.bits) || nr > len(t.rhs) {
			return model_minimize(m, goal, search = s)
		}
		r, c: [dynamic]int
		a: [dynamic]f64
		defer delete(r)
		defer delete(c)
		defer delete(a)
		// Divide by the row gcd before branching on integer slacks.
		maximum: [256]int
		for row, i in t.f.linears {
			assert(len(row.enforcement) == 0)
			if row.k < 0 {return .Unsat, 0, nil}
			divisor := 1
			if len(row.weights) > 0 {
				divisor = row.weights[0]
				for w in row.weights {divisor = int(lp_gcd(i128(divisor), i128(w)))}
			}
			maximum[i] = row.k / divisor
			t.rhs[i] = maximum[i]
			for l, k in row.lits {
				w := row.weights[k] / divisor
				if w > 1000000 {return model_minimize(m, goal, search = s)}
				if lit_is_neg(l) {t.rhs[i] -= w; w = -w}
				append(&r, i)
				append(&c, int(lit_var(l)))
				append(&a, f64(w))
			}
		}
		for clause, j in t.f.clauses {
			i := j + len(t.f.linears)
			if len(clause) == 0 {return .Unsat, 0, nil}
			// At least one true literal, slack = number true minus one.
			maximum[i] = len(clause) - 1
			t.rhs[i] = -1
			seen: [128]bool
			for l in clause {
				if seen[lit_var(l)] {return model_minimize(m, goal, search = s)}
				seen[lit_var(l)] = true
				if lit_is_neg(l) {t.rhs[i] += 1}
				append(&r, i)
				append(&c, int(lit_var(l)))
				append(&a, 1.0 if lit_is_neg(l) else -1.0)
			}
		}
		t.lp = lp_make(nr, n, r[:], c[:], a[:])
		lp := &t.lp
		defer lp_destroy(lp)
		lp.interrupt = pb_interrupt
		lp.interrupt_data = &t
		lp.perturb = false
		for i in 0 ..< nr {
			lp.b[i] = f64(t.rhs[i])
			lp.hi[n + i] = f64(maximum[i])
		}
		for l, k in goal.lits {
			w := goal.weights[k] if goal.weights != nil else 1
			if lit_is_neg(l) {t.constant += w; w = -w}
			t.objective[lit_var(l)] += w
		}
		s.bound = t.constant
		for a, j in t.objective[:n] {
			lp.cost[j] = f64(a)
			lp.hi[j] = 1
			s.bound += min(0, a)
		}
		for l in m.hints {t.bits[lit_var(l)] = !lit_is_neg(l)}
		pb_candidate(&t)
		s.lp_stats.setup_time = time.tick_since(t.start)
		complete := pb_visit(&t, 0)
		s.lp_work = f64(lp.work) * LP_WORK_SECONDS
		s.deterministic_time = s.lp_work
		if t.best == nil {return (.Unsat if complete else .Unknown), 0, nil}
		s.optimal = complete
		if complete {s.bound = t.cost}
		return .Sat, t.cost, t.best
	}
}
