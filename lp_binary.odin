package loki

import "base:intrinsics"
import "base:runtime"
import "core:math"
import "core:time"

// Only the optimization benchmark reads this diagnostic. It does not
// change Search, the public bindings, or the work charged to the solver.
@(private)
PB_PROFILE :: #config(LOKI_PB_PROFILE, false)
when PB_PROFILE {
	@(thread_local)
	benchmark_pb_route: cstring
}

// Binary_Search selects an opt-in optimizer for a single Boolean objective.
// Unsupported inputs stay in the ordinary solver with all limits intact.
Binary_Search :: enum {
	Default,
	Tree,
	Auto,
}

@(private)
PB_Route :: enum {
	Ordinary,
	Solved,
}

@(private)
PB_Method :: enum {
	Slack,
	Boolean,
	Clausal,
}

// A clause and a normalized <= row have opposite literal conventions.
// In a unate model each variable has one direction that can only help.
// For mixed polarities keep CDCL on clauses and slack splits on linear rows.
@(private)
pb_method :: proc(f: Formula, direction: []int) -> PB_Method {
	mixed, clausal := false, true
	for clause in f.clauses {
		for l in clause {
			j := lit_var(l)
			sign := -1 if lit_is_neg(l) else 1
			mixed ||= direction[j] == -sign
			direction[j] = sign
		}
	}
	for row in f.linears {
		clausal &&= row.k == len(row.lits) - 1
		for l, k in row.lits {
			clausal &&= row.weights[k] == 1
			j := lit_var(l)
			sign := 1 if lit_is_neg(l) else -1
			mixed ||= direction[j] == -sign
			direction[j] = sign
		}
	}
	if !mixed {return .Boolean}
	return .Clausal if clausal else .Slack
}

@(private)
PB_Tree :: struct {
	lp:        LP,
	method:    PB_Method,
	fix:       bool,
	direction: [128]int,
	start:     time.Tick,
	search:    ^Search,
	sign:      int,
	allocator: runtime.Allocator,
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
	return(
		t.search.stop != nil && intrinsics.atomic_load(t.search.stop) ||
		t.search.time_limit > 0 && time.tick_since(t.start) >= t.search.time_limit \
	)
}

@(private)
pb_candidate :: proc(t: ^PB_Tree) {
	pb_offer(t, t.bits[:t.lp.n])
}

@(private)
pb_offer :: proc(t: ^PB_Tree, bits: []bool) {
	cost := goal_cost(t.goal, Snapshot{bools = bits})
	if cost >= t.cost || !formula_satisfied(t.f, bits) {return}
	if t.best == nil {
		t.best = make([]bool, len(bits), t.allocator)
		t.search.first_incumbent_time = time.tick_since(t.start)
		t.search.first_incumbent_work =
			t.search.deterministic_time + f64(t.lp.work) * LP_WORK_SECONDS
		t.search.first_objective = t.sign * cost
	}
	copy(t.best, bits)
	t.cost = cost
	t.search.solutions += 1
	if t.search.on_solution != nil {t.search.on_solution(t.search.data, []int{t.sign * cost})}
}

// For a monotone formula, each variable has one direction that
// never hurts feasibility. Start at the unconstrained objective
// minimum, then rank flips by cost per violated row helped.
// This yields only a suggestion. pb_candidate checks the original model.
@(private)
pb_start :: proc(t: ^PB_Tree) {
	lp := &t.lp
	residual: [256]int
	for a, j in t.objective[:lp.n] {t.bits[j] = a < 0}
	for i in 0 ..< lp.m {
		residual[i] = -t.rhs[i]
		for k in lp.row_start[i] ..< lp.row_start[i + 1] {
			if t.bits[lp.row_col[k]] {residual[i] += int(lp.row_val[k])}
		}
	}
	for {
		if pb_interrupt(t) {return}
		best, price, benefit := -1, 0, 0
		for sign, j in t.direction[:lp.n] {
			if sign == 0 || (sign > 0) == t.bits[j] {continue}
			gain := 0
			for k in lp.col_start[j] ..< lp.col_start[j + 1] {
				if residual[lp.col_row[k]] > 0 {gain += 1}
			}
			cost := sign * t.objective[j]
			if gain > 0 && (best < 0 || i128(cost) * i128(benefit) < i128(price) * i128(gain)) {
				best, price, benefit = j, cost, gain
			}
		}
		if best < 0 {break}
		t.bits[best] = !t.bits[best]
		for k in lp.col_start[best] ..< lp.col_start[best + 1] {
			residual[lp.col_row[k]] += t.direction[best] * int(lp.col_val[k])
		}
	}
	pb_candidate(t)
}

@(private)
PB_Fix :: struct {
	cols:  [128]u8,
	n:     int,
	split: int,
}

@(private)
// A*x + slack = rhs. Add a multiple of each equality to zero (Farkas)
// or the objective. Minimize the result over the current Boolean and slack
// boxes. Arbitrary signed multipliers are safe.
// Only exactly representable integers enter the proof from the LP matrix
// and domain endpoints. With <=256 rows of <=128 terms of magnitude <=1e6,
// prices below 2^37 and objective span <= SUM_LIMIT/4, i128 suffices.
pb_cut :: proc(
	t: ^PB_Tree,
	mu: []f64,
	sign: f64,
	farkas: bool,
	fix: ^PB_Fix = nil,
	root := false,
) -> bool {
	lp := &t.lp
	scale :: 65536
	v: [128]i128
	b: i128
	if !farkas {
		if t.best == nil && !root {return false}
		b = i128(t.constant) * scale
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
	if farkas {return b > 0}
	// Only the root box covers the whole problem. Its exact minimum is
	// a valid lower bound even before the first incumbent. Round toward
	// +infinity in the internal minimization direction, then restore sign.
	if root {
		low := -lp_floor_div(-b, scale)
		if low > i128(t.sign * t.search.bound) && low <= i128(SUM_LIMIT / 4) {
			t.search.bound = t.sign * int(low)
		}
	}
	if t.best == nil {return false}
	b -= (i128(t.cost) - 1) * scale
	// Choosing the expensive endpoint of a free Boolean raises this
	// exact minimum by |a|. Only a strict violation can force the
	// other value in both children. Leave the split variable alone.
	if b <= 0 && fix != nil {
		for a, j in v[:lp.n] {
			if j == fix.split || lp.lo[j] == lp.hi[j] || abs(a) <= -b {continue}
			fix.cols[fix.n] = u8(j)
			fix.n += 1
			lp.lo[j], lp.hi[j] = f64(int(a < 0)), f64(int(a < 0))
		}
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
		if t.method == .Boolean {fraction *= f64(lp.col_start[j + 1] - lp.col_start[j])}
		if split < 0 || fraction > best {best = fraction; split = j}
	}
	pb_candidate(t)
	if split < 0 {return true}
	if t.method == .Boolean && status == .Optimal {
		for x, j in lp.x[:lp.n] {
			if lp.lo[j] != lp.hi[j] && x > 1e-6 && x < 1 - 1e-6 {t.bits[j] = t.direction[j] > 0}
		}
		pb_candidate(t)
		t.bits[split] = lp.x[split] >= 0.5
	}
	fix := PB_Fix {
		split = split,
	}
	if pb_cut(t, lp.y, -1, false, &fix if t.fix else nil, root = depth == 0) {return true}
	defer {
		for j in fix.cols[:fix.n] {lp.lo[j], lp.hi[j] = 0, 1}
	}
	// Each slack is integral because its row and all original variables
	// are integral. Prefer a fractional row activity to a fractional bit.
	// Limit recursive slack splits, then finish by branching on Booleans.
	if t.method == .Slack && status == .Optimal && depth < 128 {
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

// Keep the original experimental entry point for existing Odin callers.
experimental_pb :: proc(
	m: ^Model,
	goal: Goal,
	s: ^Search,
	adaptive := false,
) -> (
	Result,
	int,
	[]bool,
) {
	old := s.binary_search
	defer s.binary_search = old
	s.binary_search = .Auto if adaptive else .Tree
	return model_minimize(m, goal, search = s)
}

// Called before adding objective slack variables. A declined route leaves the
// model untouched and the caller retains its original start time.
@(private)
pb_try :: proc(
	m: ^Model,
	goal: Goal,
	s: ^Search,
	sign: int,
	allocator: runtime.Allocator,
	start: time.Tick,
) -> (
	PB_Route,
	Result,
	int,
	[]bool,
) {
	adaptive := s.binary_search == .Auto
	t := PB_Tree {
		fix       = adaptive,
		start     = start,
		sign      = sign,
		allocator = allocator,
		search    = s,
		f         = m.formula,
		goal      = goal,
		cost      = max(int),
	}
	n := int(t.f.num_vars)
	nr := len(t.f.linears) + len(t.f.clauses)
	when PB_PROFILE {
		benchmark_pb_route = "ordinary/unsupported"
		if len(m.ints) > 0 {benchmark_pb_route = "ordinary/integers"}
		if n > 4096 || nr > 4096 {benchmark_pb_route = "ordinary/size"}
	}
	if n < 1 ||
	   n > 4096 ||
	   nr > 4096 ||
	   len(m.ints) != 0 ||
	   len(m.rules) != 0 ||
	   len(goal.vars) != 0 ||
	   len(t.f.int_linears) != 0 ||
	   len(t.f.int_maxes) != 0 ||
	   len(t.f.int_all_differents) != 0 ||
	   s.max_deterministic_time != 0 ||
	   s.max_conflicts != 0 ||
	   s.prioritize_hints ||
	   s.initial_search != .Default ||
	   s.linearization_level != nil ||
	   s.on_initial_decision != nil {
		return .Ordinary, .Unknown, 0, nil
	}

	for row in t.f.linears {
		if len(row.enforcement) != 0 {return .Ordinary, .Unknown, 0, nil}
	}
	if pb_interrupt(&t) {
		when PB_PROFILE {benchmark_pb_route = "interrupted"}
		low, _, _ := goal_range(m, goal)
		s.bound = sign * int(low)
		return .Solved, .Unknown, 0, nil
	}
	// Disjoint sums do not need the fixed-size LP workspace. Check
	// the number of terms before allocating component storage.
	if adaptive && len(t.f.linears) > 0 {
		terms := 0
		for row in t.f.linears {terms += len(row.lits)}
		sums: [dynamic]PB_Sum
		defer delete(sums)
		if len(t.f.clauses) == 0 && terms <= 2 * n && pb_sums(t.f.linears[:], n, &sums) {
			when PB_PROFILE {benchmark_pb_route = "independent"}
			return pb_independent(&t, m.hints[:], sums[:])
		}
		// Each literal occurs once in a capacity row and in the two
		// sides of its group equality. Clauses may encode either side.
		if terms == 3 * n || len(t.f.clauses) > 0 && n <= terms && terms <= 3 * n {
			route, result, value, bits := pb_pack(&t, m.hints[:])
			if route == .Solved {return route, result, value, bits}
		}
	}
	rows := t.f
	reduced: Model
	defer model_destroy(&reduced)
	if adaptive {
		direction := t.direction[:]
		if n > len(direction) {direction = make([]int, n)}
		defer if n > len(t.direction) {delete(direction)}
		t.method = pb_method(t.f, direction)
		if t.method == .Clausal {
			when PB_PROFILE {benchmark_pb_route = "clausal"}
			return pb_cdcl(&t, m)
		}
	}
	when PB_PROFILE {benchmark_pb_route = "ordinary/lp-variables"}
	if n > len(t.bits) {return .Ordinary, .Unknown, 0, nil}
	if adaptive {
		if t.method == .Boolean && nr >= 3 && pb_cliques(t.f, &reduced, len(t.rhs)) {
			rows = reduced.formula
			nr = len(rows.linears)
		}
	}
	when PB_PROFILE {benchmark_pb_route = "ordinary/lp-rows"}
	if nr > len(t.rhs) {return .Ordinary, .Unknown, 0, nil}
	when PB_PROFILE {benchmark_pb_route = "ordinary/lp-input"}
	r, c: [dynamic]int
	a: [dynamic]f64
	defer delete(r)
	defer delete(c)
	defer delete(a)
	// Divide by the row gcd before branching on integer slacks.
	maximum: [256]int
	for row, i in rows.linears {
		if row.k < 0 {return .Solved, .Unsat, 0, nil}
		divisor := 1
		if len(row.weights) > 0 {
			divisor = row.weights[0]
			for w in row.weights {divisor = int(lp_gcd(i128(divisor), i128(w)))}
		}
		maximum[i] = row.k / divisor
		t.rhs[i] = maximum[i]
		for l, k in row.lits {
			w := row.weights[k] / divisor
			if w > 1000000 {return .Ordinary, .Unknown, 0, nil}
			if lit_is_neg(l) {t.rhs[i] -= w; w = -w}
			append(&r, i)
			append(&c, int(lit_var(l)))
			append(&a, f64(w))
		}
	}
	for clause, j in rows.clauses {
		i := j + len(rows.linears)
		if len(clause) == 0 {return .Solved, .Unsat, 0, nil}
		// At least one true literal, slack = number true minus one.
		maximum[i] = len(clause) - 1
		t.rhs[i] = -1
		seen: [128]bool
		for l in clause {
			if seen[lit_var(l)] {return .Ordinary, .Unknown, 0, nil}
			seen[lit_var(l)] = true
			if lit_is_neg(l) {t.rhs[i] += 1}
			append(&r, i)
			append(&c, int(lit_var(l)))
			append(&a, 1.0 if lit_is_neg(l) else -1.0)
		}
	}
	when PB_PROFILE {
		benchmark_pb_route = "lp-boolean" if t.method == .Boolean else "lp-slack"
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
	t.constant = pb_objective(goal, t.objective[:n])
	s.bound = sign * t.constant
	for a, j in t.objective[:n] {
		lp.cost[j] = f64(a)
		lp.hi[j] = 1
		s.bound += sign * min(0, a)
	}
	if pb_interrupt(&t) {return .Solved, .Unknown, 0, nil}
	for l in m.hints {t.bits[lit_var(l)] = !lit_is_neg(l)}
	pb_candidate(&t)
	if t.method == .Boolean && t.best == nil {pb_start(&t)}
	s.lp_stats.setup_time = time.tick_since(t.start)
	complete := pb_visit(&t, 0)
	s.lp_work = f64(lp.work) * LP_WORK_SECONDS
	s.deterministic_time = s.lp_work
	return pb_finish(&t, complete)
}

@(private)
pb_objective :: proc(goal: Goal, objective: []int) -> (constant: int) {
	for l, k in goal.lits {
		w := goal.weights[k] if goal.weights != nil else 1
		if lit_is_neg(l) {constant += w; w = -w}
		objective[lit_var(l)] += w
	}
	return
}

@(private)
pb_finish :: proc(t: ^PB_Tree, complete: bool) -> (PB_Route, Result, int, []bool) {
	s := t.search
	if t.best == nil {return .Solved, (.Unsat if complete else .Unknown), 0, nil}
	s.optimal = complete
	if complete {s.bound = t.sign * t.cost; s.proven_goals = 1}
	s.final_bound = s.bound
	return .Solved, .Sat, t.cost, t.best
}

// All pair conflicts must be covered before replacing the LP rows.
// Every output group is pairwise incompatible, so its at-most-one row is
// valid. Incumbents still have to satisfy the original formula.
@(private)
pb_cliques :: proc(f: Formula, reduced: ^Model, limit: int) -> bool {
	for c in f.clauses {if len(c) != 2 {return false}}
	for row in f.linears {
		if len(row.lits) != 2 ||
		   row.k != 1 ||
		   row.weights[0] != 1 ||
		   row.weights[1] != 1 {return false}
	}
	pairs := make([][2]Literal, len(f.linears))
	defer delete(pairs)
	graph := Formula {
		num_vars = f.num_vars,
	}
	defer delete(graph.clauses)
	append(&graph.clauses, ..f.clauses[:])
	for row, i in f.linears {
		pairs[i] = {lit_not(row.lits[0]), lit_not(row.lits[1])}
		append(&graph.clauses, pairs[i][:])
	}
	groups, _ := find_cliques(&graph)
	defer cliques_destroy(&groups)
	count := len(groups.start) - 1
	if count >= len(graph.clauses) || count > limit {return false}
	for covered in groups.covered {if !covered {return false}}
	reduced.formula.num_vars = f.num_vars
	for i in 0 ..< count {
		add_linear(reduced, groups.lits[groups.start[i]:groups.start[i + 1]], nil, .Le, 1)
	}
	return true
}

// For a unit-weight sum <= n-1, at least one literal must be false.
// The temporary copy owns both the watched clauses and the changing
// objective cutoff. The caller's model can be solved again unchanged.
@(private)
pb_clausal_model :: proc(m: ^Model) -> (out: Model) {
	out.formula.num_vars = m.formula.num_vars
	append(&out.hints, ..m.hints[:])
	for clause in m.formula.clauses {add_clause(&out, ..clause)}
	for row in m.formula.linears {
		c := make([]Literal, len(row.lits))
		for l, i in row.lits {c[i] = lit_not(l)}
		append(&out.formula.clauses, c)
	}
	return
}

// A single objective on a private solver only ever needs tighter bounds.
// Keep the cutoff at the root. All learned clauses and root assignments
// implied by the previous problem remain valid after each tightening.
@(private)
pb_cdcl :: proc(t: ^PB_Tree, original: ^Model) -> (PB_Route, Result, int, []bool) {
	search := t.search
	m := pb_clausal_model(original)
	defer model_destroy(&m)
	if search.presolve {
		deadline :=
			time.tick_add(t.start, search.time_limit) if search.time_limit > 0 else time.Tick{}
		reduced, report := formula_presolve(&m.formula, deadline = deadline, stop = search.stop)
		formula_destroy(&m.formula)
		m.formula = reduced
		search.presolve_report = report
	}

	// Normalization absorbs the objective constant into the RHS, even
	// for repeated variables and complementary literals. The initial
	// cutoff admits every assignment, so we can install watches once.
	minimum, span, _ := goal_range(original, t.goal)
	high := int(minimum + span)
	con := u32(len(m.formula.linears))
	add_linear_le(&m, t.goal.lits, t.goal.weights, 1, high, nil, keep_redundant = true)
	row := &m.formula.linears[con]
	low := high - row.k
	search.bound = t.sign * low
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	defer {
		search.conflicts = s.conflicts
		search.decisions = s.decisions
		search.restarts = s.restarts
		search.propagated = s.propagated
		search.deterministic_time = search_work_used(&s, search)
	}
	s.stop = search.stop
	s.linearization_level = 0
	// Only presolve can add rows besides the cutoff. Keep SAT
	// restarts and try the cheaper polarity again after backtracking.
	// Explicit hints take precedence over the objective preference.
	s.restart_schedule = .Geometric
	s.phase_saving = false
	_ = initial_search(&s, &m, t.goal, .Coefficients)
	hints_apply(&m, &s)
	flips: PB_Flips
	defer pb_flips_destroy(&flips)
	bits := make([]bool, m.formula.num_vars)
	defer delete(bits)
	for {
		status := search_round(&s, search, t.start, nil, 0)
		if status != .Sat {
			// At level zero every improving assignment pays at least the
			// already charged terms. The saved witness may be outside the cutoff.
			if status == .Unknown {
				charged := row.k - s.slack[con]
				search.bound = t.sign * min(t.cost, low + charged)
			}
			return pb_finish(t, status == .Unsat)
		}
		for &bit, j in bits {bit = s.values[j] == .True}
		search.deterministic_time = search_work_used(&s, search)
		prev := t.cost
		pb_offer(t, bits)
		ensure(t.cost < prev, "loki: invalid Boolean optimization witness")
		if t.cost == low {return pb_finish(t, true)}

		// Only clauses may constrain a private penalty literal. Presolve
		// can introduce additional rows, in which case skip the heuristic.
		if con == 0 && !pb_interrupt(t) {
			if prev == max(int) {flips = pb_flips_make(t, m.formula.clauses[:], row)}
			pb_improve(t, &flips, row, bits)
			s.search_work += flips.work
			flips.work = 0
			if t.cost == low {return pb_finish(t, true)}
		}

		// Remove non-root charges before changing k. Recheck immediately:
		// a new cap can force literals without a new trail event.
		backtrack(&s, 0)
		k := t.cost - low - 1
		s.slack[con] -= row.k - k
		row.k = k
		if linear_check(&s, con) != NO_REASON {return pb_finish(t, true)}
	}
}
