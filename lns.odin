package loki

import "core:math"
import "core:time"

// Large neighbourhood search (LNS), CP-SAT's main tool for improving a
// solution: keep the best solution, free a part of the model (a
// neighbourhood), hold everything else at its best value, and search the
// freed part for a cheaper solution under a small budget. Here the held
// values are assumptions on the optimizing solver itself, so what one try
// learns stays learned for the next one and for the main search.
//
// The neighbourhoods are CP-SAT's generic ones: random variables, variables
// close together in the constraint graph, and the variables of random
// constraints. Each kind keeps its own size, a fraction of the variables:
// it grows after a try that finished within its budget (Sat or Unsat) and
// shrinks after one that ran out, so the tries settle where about half of
// them finish.

// Neighbourhood is a way to choose the variables an LNS try frees.
Neighbourhood :: enum {
	Random_Variables, // any variables
	Constraint_Graph, // a variable, then the variables it shares constraints with, breadth first
	Random_Constraints, // every variable of some random constraints
	Groups, // whole sets supplied by the caller
}

// Lns_Round describes one search under temporary holds. Unsat with
// local=true rules out an improvement only with those holds in force.
Lns_Round :: struct {
	kind:                                           Neighbourhood,
	goal:                                           int, // zero-based priority under improvement
	fraction:                                       f64, // requested share, before rounding or whole constraints
	gain:                                           int, // decrease in the active cost, zero unless Sat
	released:                                       int, // distinct choices, excluding root-fixed variables
	result:                                         Result,
	local:                                          bool,
	work:                                           f64,
	setup:                                          time.Duration, // phases, selection and holds, excluding repair
	pool, selected, holds:                          int,
	start_work, setup_work, lp_work, next_fraction: f64,
	start_time, end_time, lp_time:                  time.Duration,
	conflicts, decisions, propagated:               int,
	// Extra diagnostics in LOKI_LNS_PROFILE builds only.
	fixed, objective, integers, positive:           int,
	open, overlap, components, constraints:         int,
	propagation, reused:                            int,
	trace:                                          u64,
}

// Experimental policies for the last objective only. A zero value preserves
// the portfolio and inherits its per-selector history across goals.
Lns_Tuning :: struct {
	start_fraction: f64, // in (0,1] resets sizes and step counts on the first draw
	halve:          bool, // halve after interruption instead of the diminishing step
	short:          bool, // spend a fifth of the usual budget per draw
	relaxation:     bool, // borrow existing LP phases during reconstruction
	alternatives:   bool, // let propagation exclude incumbent-false alternatives
	free_integers:  bool, // omit integer holds, including on auxiliary counts
}

@(private)
lns_reset_size :: proc(lns: ^Lns, fraction := 0.5) {
	for &x in lns.size {x = fraction}
	lns.changes = {}
}

@(private)
lns_release_integers :: proc(lns: ^Lns, s: ^Solver) {
	s.search_work += len(lns.fixable) - lns.num_bools
	for id in lns.num_bools ..< len(lns.fixable) {
		if lns.fixable[id] && !lns.free[id] {
			lns.free[id] = true
			append(&lns.queue, i32(id))
			s.search_work += 1
		}
	}
}

// Keep the chosen incumbent-true decisions outside the draw. A replacement
// may need any of the currently unused alternatives, even a distant one.
@(private)
lns_release_alternatives :: proc(lns: ^Lns, s: ^Solver, snap: Snapshot) {
	s.search_work += lns.num_bools
	for id in 0 ..< lns.num_bools {
		if !snap.bools[id] && lns.fixable[id] && !lns.free[id] {
			lns.free[id] = true
			append(&lns.queue, i32(id))
			s.search_work += 1
		}
	}
}

@(private)
lns_unfixed :: proc(s: ^Solver, lns: ^Lns, id: i32) -> bool {
	x := int(id) - lns.num_bools
	if x < 0 {return s.values[id] == .Undef}
	return s.int_lb[x] < s.int_ub[x]
}

// LNS_BUDGET is the deterministic time one LNS try may use. MAIN_BUDGET is
// how long the main search first runs between LNS tries; each run that ends
// with no answer doubles it for that goal.
@(private)
LNS_BUDGET :: 0.05

@(private)
MAIN_BUDGET :: 0.1

// LNS_SHARE is the part of the deterministic time LNS tries get; the main
// search gets the rest.
@(private)
LNS_SHARE :: 0.8

// Lns is the state of an LNS over one model. Variables are numbered by id:
// the Boolean variables of the model first (id = Var), then its integers (id
// = num_bools + Int_Var).
@(private)
Lns :: struct {
	rng:          u64,
	groups:       [][]Var,
	group_order:  []i32,
	group_visits: int,
	all_groups:   bool,
	num_bools:    int,
	fixable:      []bool, // by id: may be held (not a goal's slack, not a rule label)
	pool:         []i32, // the fixable ids, in the order the last lns_take left them
	con_order:    []i32, // the constraint numbers, likewise
	var_start:    []int, // by id, CSR: the constraints each variable is in
	var_cons:     []i32,
	con_start:    []int, // by constraint, CSR: its variables
	con_vars:     []i32,
	size:         [Neighbourhood]f64, // the fraction of fixable variables each kind frees
	changes:      [Neighbourhood]int, // how many times size has changed, for the step
	next:         Neighbourhood, // next in the regular rotation
	retry:        Maybe(Neighbourhood), // one extra draw before resuming rotation
	free:         []bool, // by id: freed in the current try
	queue:        [dynamic]i32,
	held:         [dynamic]bool, // by solver variable: an assumption of the current try
	held_lits:    [dynamic]Literal,
}

// lns_make builds the LNS state for m, whose last goal_cons integer
// constraints are goal bounds (left out of the constraint graph), and whose
// slack integers and rule labels are never held. A seed of 0 picks a fixed
// one.
@(private)
lns_make :: proc(
	m: ^Model,
	bounds: []Goal_Bound,
	goal_cons: int,
	seed: u64,
	reduced: ^Formula = nil,
	groups: [][]Var = nil,
) -> (
	lns: Lns,
) {
	f := reduced if reduced != nil else &m.formula
	nb := int(f.num_vars)
	n := nb + len(f.int_domains)
	lns.rng = seed if seed != 0 else 0x9e3779b97f4a7c15
	lns.num_bools = nb
	lns.fixable = make([]bool, n)
	lns.free = make([]bool, n)
	for &x in lns.fixable {
		x = true
	}
	if reduced != nil {
		for c in reduced.clauses {
			if len(c) == 1 {
				lns.fixable[lit_var(c[0])] = false
			}
		}
	}
	for gb in bounds {
		lns.fixable[nb + int(gb.slack)] = false
	}
	for r in m.rules {
		lns.fixable[lit_var(r.label)] = false
	}
	// A literal the model made about an integer belongs to it: it is held or
	// freed with the integer, never alone, and in the constraint graph it
	// stands for the integer.
	owner := make([]i32, n)
	defer delete(owner)
	for &o, id in owner {
		o = i32(id)
	}
	for info, x in m.ints {
		for vl in info.lits {
			owner[lit_var(vl.lit)] = i32(nb + x)
			lns.fixable[lit_var(vl.lit)] = false
		}
		for vl in info.eqs {
			owner[lit_var(vl.lit)] = i32(nb + x)
			lns.fixable[lit_var(vl.lit)] = false
		}
	}
	lns_reset_size(&lns)
	pool: [dynamic]i32
	for x, id in lns.fixable {
		if x {
			append(&pool, i32(id))
		}
	}
	lns.pool = pool[:]

	if len(groups) > 0 {
		// Presolve retains original IDs and emits units for fixed values.
		// The group path never needs the constraint graph.
		lns.groups = groups
		lns.group_order = make([]i32, len(groups))
		for &index, i in lns.group_order {
			index = i32(i)
		}
		return lns
	}

	// The constraint graph: every clause, sum and integer sum but the goals'.
	n_int_cons := len(f.int_linears) - goal_cons
	num_cons := len(f.clauses) + len(f.linears) + n_int_cons
	lns.con_start = make([]int, num_cons + 1)
	con_vars: [dynamic]i32
	c := 0
	for cl in f.clauses {
		lns.con_start[c] = len(con_vars)
		for l in cl {
			append(&con_vars, owner[lit_var(l)])
		}
		c += 1
	}
	for lin in f.linears {
		lns.con_start[c] = len(con_vars)
		for l in lin.lits {
			append(&con_vars, owner[lit_var(l)])
		}
		for l in lin.enforcement {
			append(&con_vars, owner[lit_var(l)])
		}
		c += 1
	}
	for il in f.int_linears[:n_int_cons] {
		lns.con_start[c] = len(con_vars)
		for l in il.lits {
			append(&con_vars, owner[lit_var(l)])
		}
		for x in il.vars {
			append(&con_vars, i32(nb + int(x)))
		}
		for l in il.enforcement {
			append(&con_vars, owner[lit_var(l)])
		}
		c += 1
	}
	lns.con_start[num_cons] = len(con_vars)
	lns.con_vars = con_vars[:]
	lns.con_order = make([]i32, num_cons)
	for &c, i in lns.con_order {
		c = i32(i)
	}

	// And by variable: count, then fill.
	lns.var_start = make([]int, n + 1)
	for v in lns.con_vars {
		lns.var_start[v + 1] += 1
	}
	for i in 0 ..< n {
		lns.var_start[i + 1] += lns.var_start[i]
	}
	lns.var_cons = make([]i32, len(lns.con_vars))
	fill := make([]int, n)
	defer delete(fill)
	copy(fill, lns.var_start[:n])
	for ci in 0 ..< num_cons {
		for p in lns.con_start[ci] ..< lns.con_start[ci + 1] {
			v := lns.con_vars[p]
			lns.var_cons[fill[v]] = i32(ci)
			fill[v] += 1
		}
	}
	return lns
}

@(private)
lns_destroy :: proc(lns: ^Lns) {
	delete(lns.group_order)
	delete(lns.fixable)
	delete(lns.pool)
	delete(lns.con_order)
	delete(lns.free)
	delete(lns.var_start)
	delete(lns.var_cons)
	delete(lns.con_start)
	delete(lns.con_vars)
	delete(lns.queue)
	delete(lns.held)
	delete(lns.held_lits)
}

// lns_random returns a number from 0 to below - 1 (splitmix64).
@(private)
lns_random :: proc(lns: ^Lns, below: int) -> int {
	lns.rng += 0x9e3779b97f4a7c15
	z := lns.rng
	z = (z ~ (z >> 30)) * 0xbf58476d1ce4e5b9
	z = (z ~ (z >> 27)) * 0x94d049bb133111eb
	z ~= z >> 31
	return int(z % u64(below))
}

// lns_take returns the next element of a random order of items, by partial
// Fisher-Yates: items[:taken^] are the ones handed out so far. It reports
// false when every item has been taken.
@(private)
lns_take :: proc(lns: ^Lns, items: []i32, taken: ^int) -> (i32, bool) {
	i := taken^
	if i == len(items) {
		return 0, false
	}
	j := i + lns_random(lns, len(items) - i)
	items[i], items[j] = items[j], items[i]
	taken^ = i + 1
	return items[i], true
}

// lns_choose marks the variables the next try frees in lns.free, and
// returns the kind it used. It frees the kind's share of the fixable
// variables; Random_Constraints frees every variable of each constraint it
// picks, so it may go past that by up to one constraint's worth. Every loop
// takes each variable or constraint at most once, so it always ends.
@(private)
lns_choose :: proc(lns: ^Lns, only: Maybe(Neighbourhood) = nil) -> Neighbourhood {
	kind := lns.next
	if selected, ok := only.?; ok {
		kind = selected
	} else if retry, ok := lns.retry.?; ok {
		kind = retry
	} else {
		// Preserve the original three-way rotation.
		lns.next = Neighbourhood((int(kind) + 1) % int(Neighbourhood.Groups))
	}
	for &x in lns.free {
		x = false
	}
	clear(&lns.queue)
	want := clamp(int(math.ceil(lns.size[kind] * f64(len(lns.pool)))), 1, len(lns.pool))
	freed := 0
	free_one :: proc(lns: ^Lns, v: i32, freed: ^int) {
		if lns.fixable[v] && !lns.free[v] {
			lns.free[v] = true
			freed^ += 1
			append(&lns.queue, v)
		}
	}
	// next_free frees a variable not yet free, in random order, or reports
	// false when there's none left.
	pool_taken := 0
	next_free :: proc(lns: ^Lns, pool_taken: ^int, freed: ^int) -> bool {
		for {
			v, ok := lns_take(lns, lns.pool, pool_taken)
			if !ok {
				return false
			}
			if !lns.free[v] {
				free_one(lns, v, freed)
				return true
			}
		}
	}

	switch kind {
	case .Groups:
		taken := 0
		lns.group_visits = 0
		for freed < want {
			index, ok := lns_take(lns, lns.group_order, &taken)
			if !ok {break}
			group := lns.groups[index]
			lns.group_visits += 1 + len(group)
			for v in group {
				if int(v) < lns.num_bools {
					free_one(lns, i32(v), &freed)
				}
			}
		}
		lns.all_groups = taken == len(lns.groups)
	case .Random_Variables:
		for freed < want && next_free(lns, &pool_taken, &freed) {
		}
	case .Constraint_Graph:
		head := 0
		for freed < want {
			if head == len(lns.queue) {
				if !next_free(lns, &pool_taken, &freed) { 	// a new start
					break
				}
				continue
			}
			v := lns.queue[head]
			head += 1
			// v's constraints, and each one's variables, from a random place
			cs, ce := lns.var_start[v], lns.var_start[v + 1]
			if ce == cs {
				continue
			}
			start := lns_random(lns, ce - cs)
			for k in 0 ..< ce - cs {
				ci := lns.var_cons[cs + (k + start) % (ce - cs)]
				vs, ve := lns.con_start[ci], lns.con_start[ci + 1]
				if ve == vs {
					continue
				}
				off := lns_random(lns, ve - vs)
				for j in 0 ..< ve - vs {
					free_one(lns, lns.con_vars[vs + (j + off) % (ve - vs)], &freed)
					if freed >= want {
						break
					}
				}
				if freed >= want {
					break
				}
			}
		}
	case .Random_Constraints:
		cons_taken := 0
		for freed < want {
			ci, ok := lns_take(lns, lns.con_order, &cons_taken)
			if !ok {
				// Every constraint is used up: the rest are in none.
				if !next_free(lns, &pool_taken, &freed) {
					break
				}
				continue
			}
			// The whole constraint, even past want: half a constraint
			// can't change the way its variables share it.
			for p in lns.con_start[ci] ..< lns.con_start[ci + 1] {
				free_one(lns, lns.con_vars[p], &freed)
			}
		}
	}
	return kind
}

// lns_hold appends to assumptions the literals that hold every fixable
// variable lns.free leaves out at its value in snap, and marks them in
// lns.held. It returns the solver to level 0.
@(private)
lns_hold :: proc(lns: ^Lns, s: ^Solver, snap: Snapshot, assumptions: ^[dynamic]Literal) {
	for l in lns.held_lits {
		lns.held[lit_var(l)] = false
	}
	clear(&lns.held_lits)
	s.search_work += len(lns.fixable) + lns.group_visits
	hold :: proc(lns: ^Lns, l: Literal, assumptions: ^[dynamic]Literal) {
		v := int(lit_var(l))
		if v >= len(lns.held) {
			resize(&lns.held, v + 1)
		}
		lns.held[v] = true
		append(&lns.held_lits, l)
		append(assumptions, l)
	}
	for v in 0 ..< lns.num_bools {
		if lns.fixable[v] && !lns.free[v] {
			l := lit_pos(Var(v))
			hold(lns, l if snap.bools[v] else lit_not(l), assumptions)
		}
	}
	for x in 0 ..< len(snap.ints) {
		id := lns.num_bools + x
		if !lns.fixable[id] || lns.free[id] {
			continue
		}
		value := snap.ints[x]
		// x >= value, and x < the next value above it
		if l, fixed := solver_bound_lit(s, Int_Var(x), value); fixed == .Undef {
			hold(lns, l, assumptions)
		}
		if above, ok := dom_next_ge(s.formula.int_domains[x], value + 1); ok {
			if l, fixed := solver_bound_lit(s, Int_Var(x), above); fixed == .Undef {
				hold(lns, lit_not(l), assumptions)
			}
		}
	}
	backtrack(s, 0)
}

// lns_blamed reports whether the last solve's failed assumptions include one
// of the current try's held literals: if not, its Unsat didn't depend on the
// neighbourhood, and holds for the whole model.
@(private)
lns_blamed :: proc(lns: ^Lns, s: ^Solver) -> bool {
	for l in s.failed_assumptions {
		v := int(lit_var(l))
		if v < len(lns.held) && lns.held[v] {
			return true
		}
	}
	return false
}

// A first improvement can arrive long before the neighbourhood is
// exhausted. Optionally retain its size, or sample the successful selector
// once more. A bonus draw cannot earn another bonus.
@(private)
lns_feedback :: proc(
	lns: ^Lns,
	kind: Neighbourhood,
	result: Result,
	keep_size, repeat: bool,
	halve := false,
) {
	if halve && result == .Unknown {
		lns.size[kind] = max(0.001, lns.size[kind] * 0.5)
		lns.changes[kind] += 1
	} else if result != .Sat || (kind != .Groups && !keep_size) {
		lns_learn(lns, kind, result != .Unknown)
	}
	if repeat && result == .Sat && lns.retry == nil {
		lns.retry = kind
	} else {
		lns.retry = nil
	}
}

// lns_learn grows or shrinks the size of kind's neighbourhoods: bigger after
// a try that finished, smaller after one that ran out of budget. The step
// shrinks as the size settles.
@(private)
lns_learn :: proc(lns: ^Lns, kind: Neighbourhood, finished: bool) {
	lns.changes[kind] += 1
	step := 1 + 1 / math.sqrt(f64(lns.changes[kind]))
	x := lns.size[kind]
	if finished {
		x = min(1 - (1 - x) / step, x * step)
	} else {
		x = max(x / step, 1 - (1 - x) * step)
	}
	lns.size[kind] = clamp(x, 0.001, 1)
}

// solver_phases_from makes snap the values s tries first: solution-guided
// search, which every LNS try starts from.
@(private)
solver_phases_from :: proc(s: ^Solver, snap: Snapshot) {
	for b, v in snap.bools {
		s.polarity[v] = b
	}
	for value, x in snap.ints {
		solver_set_int_phase(s, Int_Var(x), value)
	}
}

// Phases is a copy of a solver's phases (Boolean polarities and integer
// phases), so the main search can have its own back after an LNS try.
@(private)
Phases :: struct {
	polarity:  [dynamic]bool,
	int_phase: [dynamic]Maybe(int),
}

@(private)
phases_save :: proc(s: ^Solver, p: ^Phases) {
	backtrack(s, 0) // a solution still on the trail is a phase to keep
	resize(&p.polarity, len(s.polarity))
	copy(p.polarity[:], s.polarity[:])
	resize(&p.int_phase, len(s.int_phase))
	copy(p.int_phase[:], s.int_phase)
}

// phases_restore puts back what phases_save copied. Variables made since
// keep the phases they have.
@(private)
phases_restore :: proc(s: ^Solver, p: Phases) {
	// Off the trail first: backtracking saves each value it undoes as its
	// variable's phase, which would undo this.
	backtrack(s, 0)
	copy(s.polarity[:], p.polarity[:])
	copy(s.int_phase, p.int_phase[:])
}

@(private)
phases_destroy :: proc(p: ^Phases) {
	delete(p.polarity)
	delete(p.int_phase)
}
