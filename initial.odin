package loki

// Initial_Search only seeds a fresh optimizer. Higher priority terms get
// less than one conflict bump. Saved phases and learned activity then evolve
// normally. Explicit LP settings still apply in every round.
Initial_Search :: enum {
	Default,
	Polarity,
	Activity,
	Coefficients,
	Relaxation,
	Objective,
	Selective,
}

// Goals have already been converted to minimization. A negative literal
// contributes w*(1-x), so its marginal cost is -w. Combine repeated terms
// before comparing magnitudes. Constant domains need no preference.
@(private)
initial_search :: proc(s: ^Solver, m: ^Model, goal: Goal, mode: Initial_Search) -> bool {
	if mode == .Default || len(goal.lits) + len(goal.vars) == 0 {return false}
	can_guide := len(m.hints) == 0 && len(m.int_hints) == 0
	if mode == .Relaxation {return can_guide}
	n := int(m.formula.num_vars)
	delta := make([]int, n)
	defer delete(delta)
	s.search_work += 3 * n + len(goal.lits)
	for l, i in goal.lits {
		w := goal.weights[i] if goal.weights != nil else 1
		delta[lit_var(l)] += -w if lit_is_neg(l) else w
	}
	largest := 0
	varies := false
	for w, i in delta {
		largest = max(largest, abs(w))
		if w != delta[0] {varies = true}
	}
	if mode == .Selective {
		// No order signal when all Boolean marginals agree. Only borrow
		// phases from a nearly integral point in this case.
		if !can_guide || largest == 0 {return false}
		if !varies {
			s.check_rounding = true
			return false
		}
		return true
	}
	for w, i in delta {
		if w == 0 {continue}
		if mode != .Activity {s.polarity[i] = w < 0}
		if mode != .Polarity && varies {
			s.activity[i] = 0.5 * f64(abs(w)) / f64(largest)
		}
	}
	if mode != .Polarity && varies {
		// A bulk change can invalidate every heap edge.
		s.search_work += 2 * len(s.order.heap)
		for i := len(s.order.heap) / 2 - 1; i >= 0; i -= 1 {
			heap_sift_down(&s.order, s.activity[:], i)
		}
	}
	if mode != .Activity && len(goal.vars) > 0 {
		cost := make([]i128, len(s.int_phase))
		defer delete(cost)
		s.search_work += 2 * len(cost) + len(goal.vars)
		for x, i in goal.vars {cost[x] += i128(goal.coefs[i] if goal.coefs != nil else 1)}
		for a, i in cost {
			if a == 0 {continue}
			d := m.formula.int_domains[i]
			s.search_work += len(s.int_enc[i])
			solver_set_int_phase(s, Int_Var(i), dom_min(d) if a > 0 else dom_max(d))
		}
	}
	return mode == .Objective && varies && can_guide
}

// Inspect the first available LP point once. A collection of fractional
// choices can jointly satisfy the relaxation yet all round to false.
// The tolerance is in Boolean units, independent of objective scaling.
@(private)
initial_rounding :: proc(s: ^Solver) {
	s.check_rounding = false
	distance := f64(0)
	for c, i in s.lp_cols {
		s.search_work += 1
		if c.x >= 0 {continue}
		x := clamp(s.lp.x[i], 0, 1)
		distance += min(x, 1 - x)
		if distance > 1 {return}
	}
	s.lp_phase = true
}

// Borrow only the order. hints_apply already resolved duplicate phases and
// integer channels. A reused solver keeps its saved phases between calls.
@(private)
priority_order :: proc(m: ^Model, search: ^Search) -> []Literal {
	if search == nil || !search.prioritize_hints {return nil}
	return m.hints[:]
}

// Skip propagated and repeated variables without removing them from the
// heap. Its normal lazy removal still works if a decision is undone.
@(private)
pick_hint :: proc(s: ^Solver, order: []Literal, next: ^int) -> (Var, bool) {
	for next^ < len(order) {
		v := lit_var(order[next^])
		next^ += 1
		s.search_work += 1
		if s.values[v] == .Undef {return v, true}
		if next^ % PROPAGATE_CHECK == 0 && limit_reached(s) {break}
	}
	return 0, false
}
