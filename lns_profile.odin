package loki

// Diagnostic builds only. Observing a round must never spend search work.
// Clause IDs move during compaction, so carry their origins along with them.
LOKI_LNS_PROFILE :: #config(LOKI_LNS_PROFILE, false)

@(private)
Lns_Profile :: struct {
	current:             ^Lns_Round,
	lns:                 ^Lns,
	origin:              map[Cref]int,
	interrupted:         [dynamic]bool,
	previous:            []bool,
	reused, main_reused: int,
	propagation:         int,
	trace:               u64,
}

@(private)
profile_destroy :: proc(p: ^Lns_Profile) {
	delete(p.origin)
	delete(p.interrupted)
	delete(p.previous)
}

@(private)
profile_reuse :: proc(p: ^Lns_Profile, reason: Cref) {
	if reason & LINEAR_BIT != 0 {return}
	if id, ok := p.origin[reason]; ok && id < len(p.interrupted) && p.interrupted[id] {
		p.reused += 1
		if p.current == nil {p.main_reused += 1}
	}
}

// Measure remaining domains once, before the first branch under all holds.
// No such point exists if propagation refutes the assumptions or times out.
@(private)
profile_domains :: proc(s: ^Solver) {
	p := &s.lns_profile
	a := p.current
	if a == nil || a.open >= 0 {return}
	a.open = 0
	for id in p.lns.queue {
		if lns_unfixed(s, p.lns, id) {a.open += 1}
	}
}

@(private)
profile_begin :: proc(s: ^Solver, lns: ^Lns, a: ^Lns_Round, snap: Snapshot, goal: Goal) {
	p := &s.lns_profile
	p.current, p.lns = a, lns
	a.open = -1
	a.trace = p.trace
	a.propagation = p.propagation
	if p.previous == nil {p.previous = make([]bool, len(lns.free))}
	relevant := make([]bool, len(lns.free))
	defer delete(relevant)
	for l, i in goal.lits {
		if goal.weights == nil || goal.weights[i] != 0 {relevant[lit_var(l)] = true}
	}
	for x, i in goal.vars {
		if goal.coefs == nil || goal.coefs[i] != 0 {relevant[lns.num_bools + int(x)] = true}
	}
	for id in lns.pool {
		if !lns_unfixed(s, lns, id) {a.fixed += 1}
	}
	for id in lns.queue {
		if p.previous[id] {a.overlap += 1}
		if !lns_unfixed(s, lns, id) {continue}
		if relevant[id] {a.objective += 1}
		if int(id) >= lns.num_bools {a.integers += 1} else if snap.bools[id] {a.positive += 1}
	}
	copy(p.previous, lns.free)
	if len(lns.var_start) == 0 {return}
	// Components of the induced variable graph via shared constraints.
	seen := make([]bool, len(lns.free))
	touched := make([]bool, len(lns.con_order))
	stack: [dynamic]i32
	defer delete(seen)
	defer delete(touched)
	defer delete(stack)
	for id in lns.queue {
		if seen[id] || !lns_unfixed(s, lns, id) {continue}
		a.components += 1
		seen[id] = true
		append(&stack, id)
		for len(stack) != 0 {
			v := pop(&stack)
			for c in lns.var_cons[lns.var_start[v]:lns.var_start[v + 1]] {
				if touched[c] {continue}
				touched[c] = true
				a.constraints += 1
				for u in lns.con_vars[lns.con_start[c]:lns.con_start[c + 1]] {
					if lns.free[u] && !seen[u] && lns_unfixed(s, lns, u) {
						seen[u] = true
						append(&stack, u)
					}
				}
			}
		}
	}
}
