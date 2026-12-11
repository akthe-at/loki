package loki

import "core:math"
import "core:slice"

// Integer variables inside the solver.
//
// Each integer variable x has a lower and an upper bound, int_lb[x] and
// int_ub[x], and a list of bound literals [x >= v], int_enc[x], sorted by v.
// Every bound change comes from a bound literal: [x >= v] true raises the
// lower bound to v, and false lowers the upper bound to the value below v.
// propagate makes the change when it reaches the literal on the trail (like
// slack, the bounds count only literals before qhead), records it on
// int_trail, and backtrack undoes it.
//
// The bound literals of one variable imply each other ([x >= 7] -> [x >= 5]),
// but there are no clauses for that: propagate asks the neighbours directly,
// with CHAIN_REASON as the reason. So a new bound literal costs one variable
// and no clauses, and the solver can make them during the search: the linear
// propagator does when it tightens a bound, and so does the search when it
// decides an integer.

// CHAIN_REASON is the reason of a bound literal its neighbour implied:
// chain_from[v] holds that neighbour.
@(private)
CHAIN_REASON :: Cref(max(u32) - 1)

// PAIR_CONFLICT is a conflict of two literals, held in Solver.pair_conflict.
@(private)
PAIR_CONFLICT :: Cref(max(u32) - 2)

// INT_BIT marks a reason or conflict that is an integer linear constraint
// (together with LINEAR_BIT): the other bits are its index in
// formula.int_linears.
@(private)
INT_BIT :: Cref(1) << 30

// MAX_INT_LINEARS keeps integer row indices below the reserved reasons.
@(private)
MAX_INT_LINEARS :: int(ALL_DIFF_REASON &~ (LINEAR_BIT | INT_BIT))

// Value_Lit is one bound literal of an integer variable: lit is [x >= value].
@(private)
Value_Lit :: struct {
	value: int,
	lit:   Literal,
}

// Bound_Ref says which bound literal a Boolean variable is: [x >= value], or
// none when x is -1.
@(private)
Bound_Ref :: struct {
	x:     i32,
	value: int,
}

// Int_Entry is one bound change on int_trail: x's lower bound (or upper, if
// upper) went from old to the bound literal at trail position pos. prev is
// the entry before it for the same variable and side, or -1.
@(private)
Int_Entry :: struct {
	x:     Int_Var,
	upper: bool,
	old:   int,
	prev:  i32,
	pos:   i32,
}

// Int_Watch says: integer linear constraint con has a term with this
// coefficient (or weight) on the watched variable or literal.
@(private)
Int_Watch :: struct {
	con:  u32,
	coef: int,
}

// dom_next_ge returns the smallest value of domain d that is at least v, or
// false if there is none.
@(private)
dom_next_ge :: proc(d: []Interval, v: int) -> (int, bool) {
	lo, hi := 0, len(d) // first interval with hi >= v
	for lo < hi {
		mid := (lo + hi) / 2
		if d[mid].hi < v {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	if lo == len(d) {
		return 0, false
	}
	return max(d[lo].lo, v), true
}

// dom_prev_le returns the largest value of domain d that is at most v, or
// false if there is none.
@(private)
dom_prev_le :: proc(d: []Interval, v: int) -> (int, bool) {
	lo, hi := 0, len(d) // first interval with lo > v
	for lo < hi {
		mid := (lo + hi) / 2
		if d[mid].lo <= v {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	if lo == 0 {
		return 0, false
	}
	return min(d[lo - 1].hi, v), true
}

// dom_min and dom_max are domain d's smallest and largest values.
@(private)
dom_min :: proc(d: []Interval) -> int {
	return d[0].lo
}

@(private)
dom_max :: proc(d: []Interval) -> int {
	return d[len(d) - 1].hi
}

// enc_find returns where value is, or would go, in a sorted list of bound
// literals, and whether it is there.
@(private)
enc_find :: proc(enc: []Value_Lit, value: int) -> (int, bool) {
	return slice.binary_search_by(enc, value, proc(e: Value_Lit, v: int) -> slice.Ordering {
		return slice.cmp(e.value, v)
	})
}

// solver_new_var adds a Boolean variable to s, unassigned and in the decision
// heap, and returns it. The formula doesn't get it: it belongs to the solver.
@(private)
solver_new_var :: proc(s: ^Solver) -> Var {
	v := Var(len(s.values))
	append(&s.values, LBool.Undef)
	append(&s.levels, 0)
	append(&s.reasons, NO_REASON)
	append(&s.seen, false)
	append(&s.lbd_levels, false)
	append(&s.polarity, false) // a new bound literal is tried false first: values low
	append(&s.activity, 0)
	append(&s.trail_pos, 0)
	append(&s.bound_of, Bound_Ref{x = -1})
	if len(s.max_var_watches) != 0 {
		append(&s.max_reasons, Max_Reason{})
	}
	if s.all_diff_reasons.allocator.procedure != nil {
		append(&s.all_diff_reasons, nil)
	}
	append(&s.chain_from, NO_LITERAL)
	for _ in 0 ..< 2 {
		append(&s.watches, make([dynamic]Watch, s.allocator))
		append(&s.lin_watches, make([dynamic]Lin_Watch, s.allocator))
		append(&s.int_lit_watches, make([dynamic]Int_Watch, s.allocator))
	}
	heap_grow(&s.order)
	heap_insert(&s.order, s.activity[:], v)
	return v
}

// int_lit_get returns the bound literal [x >= value], making it if x has none
// yet. value must be one of x's values above its smallest. A new literal is
// unassigned, so during the search only ask for one inside the bounds:
// int_lb[x] < value <= int_ub[x].
@(private)
int_lit_get :: proc(s: ^Solver, x: Int_Var, value: int) -> Literal {
	enc := &s.int_enc[x]
	i, found := enc_find(enc[:], value)
	if found {
		return enc[i].lit
	}
	l := lit_pos(solver_new_var(s))
	s.bound_of[lit_var(l)] = Bound_Ref {
		x     = i32(x),
		value = value,
	}
	inject_at(enc, i, Value_Lit{value = value, lit = l})
	if phase, ok := s.int_phase[x].?; ok {
		s.polarity[lit_var(l)] = value <= phase // see solver_set_int_phase
	}
	return l
}

// solver_bound_lit returns the bound literal [x >= v] for use in the next
// solve's assumptions, making it if needed. It first returns the solver to
// level 0, so read any solution before calling it. When [x >= v] can't be
// anything but true (v at or below x's smallest value) or false (above its
// largest), there's no literal: fixed says which.
@(private)
solver_bound_lit :: proc(s: ^Solver, x: Int_Var, v: int) -> (l: Literal, fixed: LBool) {
	backtrack(s, 0)
	d := s.formula.int_domains[x]
	if v <= dom_min(d) {
		return NO_LITERAL, .True
	}
	value, ok := dom_next_ge(d, v)
	if !ok {
		return NO_LITERAL, .False
	}
	l = int_lit_get(s, x, value)
	// Level 0 is fully propagated, so the bounds are exact. A literal made
	// outside them is fixed already; nothing else would assign it.
	if lit_value(s, l) == .Undef {
		if value <= s.int_lb[x] {
			assign(s, l, NO_REASON)
		} else if value > s.int_ub[x] {
			assign(s, lit_not(l), NO_REASON)
		}
	}
	return l, .Undef
}

// int_value_now is x's value in the solver's current assignment, once x is
// fixed (on .Sat, every integer is).
@(private)
int_value_now :: proc(s: ^Solver, x: Int_Var) -> int {
	return s.int_lb[x]
}

// int_init sets up the integer state of a new solver: the bounds, the bound
// literals the formula knows, the watches, and each constraint's minimum
// activity. Then it checks every constraint once, like solver_make does for
// linear constraints, and reports false if one can't hold at all.
@(private)
int_init :: proc(s: ^Solver) -> bool {
	f := s.formula
	n := len(f.int_domains)
	a := s.allocator
	s.int_lb = make([]int, n, a)
	s.int_ub = make([]int, n, a)
	s.int_lb_entry = make([]i32, n, a)
	s.int_ub_entry = make([]i32, n, a)
	s.int_phase = make([]Maybe(int), n, a)
	s.int_enc = make([][dynamic]Value_Lit, n, a)
	s.int_var_watches = make([][dynamic]Int_Watch, n, a)
	s.int_trail = make([dynamic]Int_Entry, a)
	s.int_woken = make([dynamic]u32, a)
	s.int_minact = make([]int, len(f.int_linears), a)
	s.int_max_range = make([]int, len(f.int_linears), a)
	for d, x in f.int_domains {
		s.int_lb[x] = dom_min(d)
		s.int_ub[x] = dom_max(d)
		s.int_lb_entry[x] = -1
		s.int_ub_entry[x] = -1
		s.int_enc[x] = make([dynamic]Value_Lit, a)
		s.int_var_watches[x] = make([dynamic]Int_Watch, a)
	}
	for il in f.int_lits {
		assert(!lit_is_neg(il.lit), "loki: internal error: a negative bound literal")
		s.bound_of[lit_var(il.lit)] = Bound_Ref {
			x     = i32(il.x),
			value = il.value,
		}
		append(&s.int_enc[il.x], Value_Lit{value = il.value, lit = il.lit})
	}
	for &enc in s.int_enc {
		slice.sort_by(enc[:], proc(a, b: Value_Lit) -> bool {return a.value < b.value})
	}

	assert(len(f.int_linears) <= MAX_INT_LINEARS, "loki: too many integer linear constraints")
	for c, ci in f.int_linears {
		con := u32(ci)
		minact := 0
		for l, i in c.lits {
			append(&s.int_lit_watches[l], Int_Watch{con = con, coef = c.weights[i]})
		}
		for e in c.enforcement {
			append(&s.int_lit_watches[e], Int_Watch{con = con, coef = 0})
		}
		for x, i in c.vars {
			coef := c.coefs[i]
			lb, ub := s.int_lb[x], s.int_ub[x]
			append(&s.int_var_watches[x], Int_Watch{con = con, coef = coef})
			// In two steps: int_sum_fits bounds coef * lb and the running
			// sums, but coef * ub alone can be past max(int).
			minact += coef * lb
			if coef < 0 {
				minact += coef * (ub - lb)
			}
			s.int_max_range[ci] = max(s.int_max_range[ci], abs(coef) * (ub - lb))
		}
		s.int_minact[ci] = minact
	}

	ok := true
	for _, ci in f.int_linears {
		if int_linear_check(s, u32(ci)) != NO_REASON {
			ok = false
		}
	}
	return ok
}

// int_destroy frees the integer state.
@(private)
int_destroy :: proc(s: ^Solver) {
	a := s.allocator
	delete(s.int_lb, a)
	delete(s.int_ub, a)
	delete(s.int_lb_entry, a)
	delete(s.int_ub_entry, a)
	delete(s.int_phase, a)
	for e in s.int_enc {
		delete(e)
	}
	delete(s.int_enc, a)
	for w in s.int_var_watches {
		delete(w)
	}
	delete(s.int_var_watches, a)
	delete(s.int_trail)
	delete(s.int_woken)
	delete(s.int_minact, a)
	delete(s.int_max_range, a)
}

// int_count adds p's weight to every integer constraint it is a term of, and
// wakes them for int_propagate. propagate calls it as soon as qhead passes p,
// before anything can return a conflict: backtrack takes back the weights of
// every literal qhead has passed, so a count skipped here would leave the
// constraint's minimum activity too low, and a violated sum unnoticed.
@(private)
int_count :: proc(s: ^Solver, p: Literal) {
	clear(&s.int_woken)
	s.search_work += len(s.int_lit_watches[p])
	for w in s.int_lit_watches[p] {
		s.int_minact[w.con] += w.coef
		append(&s.int_woken, w.con)
	}
}

// int_propagate does the integer work for p, the literal propagate just took
// off the trail: p's weight in the constraints it's a term of, the bound it
// moves, the bound literals that follow from it, and then the constraints
// that woke up. It returns a conflict, or NO_REASON. int_count must have
// counted p first.
@(private)
int_propagate :: proc(s: ^Solver, p: Literal) -> Cref {
	v := lit_var(p)
	br := s.bound_of[v]
	if br.x < 0 {
		return int_check_woken(s)
	}
	x := Int_Var(br.x)
	d := s.formula.int_domains[x]
	if !lit_is_neg(p) {
		// [x >= value] is true
		if br.value > s.int_lb[x] {
			delta := br.value - s.int_lb[x]
			append(
				&s.int_trail,
				Int_Entry {
					x = x,
					old = s.int_lb[x],
					prev = s.int_lb_entry[x],
					pos = i32(s.trail_pos[v]),
				},
			)
			s.int_lb_entry[x] = i32(len(s.int_trail) - 1)
			s.int_lb[x] = br.value
			for w in s.int_var_watches[x] {
				if w.coef > 0 {
					s.int_minact[w.con] += w.coef * delta
					append(&s.int_woken, w.con)
				}
			}
		}
	} else {
		// [x >= value] is false: x is at most the value below it
		below, _ := dom_prev_le(d, br.value - 1)
		if below < s.int_ub[x] {
			delta := below - s.int_ub[x]
			append(
				&s.int_trail,
				Int_Entry {
					x = x,
					upper = true,
					old = s.int_ub[x],
					prev = s.int_ub_entry[x],
					pos = i32(s.trail_pos[v]),
				},
			)
			s.int_ub_entry[x] = i32(len(s.int_trail) - 1)
			s.int_ub[x] = below
			for w in s.int_var_watches[x] {
				if w.coef < 0 {
					s.int_minact[w.con] += w.coef * delta
					append(&s.int_woken, w.con)
				}
			}
		}
	}

	// Bounds that cross: x >= lb and x <= ub can't both hold.
	if s.int_lb[x] > s.int_ub[x] {
		lb_lit := s.trail[s.int_trail[s.int_lb_entry[x]].pos]
		ub_lit := s.trail[s.int_trail[s.int_ub_entry[x]].pos]
		s.pair_conflict = {lit_not(lb_lit), lit_not(ub_lit)}
		return PAIR_CONFLICT
	}

	// The neighbour: [x >= v] true makes the next literal down true, and
	// false makes the next one up false. That one tells its own neighbour.
	enc := s.int_enc[x][:]
	i, _ := enc_find(enc, br.value)
	if !lit_is_neg(p) {
		if i > 0 {
			below := enc[i - 1].lit
			switch lit_value(s, below) {
			case .True:
			case .Undef:
				s.chain_from[lit_var(below)] = p
				assign(s, below, CHAIN_REASON)
			case .False:
				s.pair_conflict = {below, lit_not(p)}
				return PAIR_CONFLICT
			}
		}
	} else if i + 1 < len(enc) {
		above := enc[i + 1].lit
		switch lit_value(s, above) {
		case .False:
		case .Undef:
			s.chain_from[lit_var(above)] = p
			assign(s, lit_not(above), CHAIN_REASON)
		case .True:
			s.pair_conflict = {lit_not(above), lit_not(p)}
			return PAIR_CONFLICT
		}
	}

	return int_check_woken(s)
}

// int_check_woken checks every constraint int_propagate woke.
@(private)
int_check_woken :: proc(s: ^Solver) -> Cref {
	for con in s.int_woken {
		if confl := int_linear_check(s, con); confl != NO_REASON {
			return confl
		}
	}
	return NO_REASON
}

// int_backtrack undoes the bound changes of every trail position from target
// on. backtrack calls it after popping the trail.
@(private)
int_backtrack :: proc(s: ^Solver, target: int) {
	for len(s.int_trail) > 0 && int(s.int_trail[len(s.int_trail) - 1].pos) >= target {
		e := pop(&s.int_trail)
		x := e.x
		if e.upper {
			delta := e.old - s.int_ub[x] // what the change took off ub
			for w in s.int_var_watches[x] {
				if w.coef < 0 {
					s.int_minact[w.con] += w.coef * delta
				}
			}
			s.int_ub[x] = e.old
			s.int_ub_entry[x] = e.prev
		} else {
			delta := s.int_lb[x] - e.old // what the change added to lb
			for w in s.int_var_watches[x] {
				if w.coef > 0 {
					s.int_minact[w.con] -= w.coef * delta
				}
			}
			s.int_lb[x] = e.old
			s.int_lb_entry[x] = e.prev
		}
	}
}

// int_linear_check propagates integer linear constraint con of the formula
// from its minimum activity, kept up to date by int_propagate.
@(private)
int_linear_check :: proc(s: ^Solver, con: u32) -> Cref {
	c := &s.formula.int_linears[con]
	return int_sum_check(s, c, c.k - s.int_minact[con], s.int_max_range[con], int_reason(con))
}

// int_reason is the reason (or conflict) that names integer constraint con:
// one of the formula's, or past them, one the LP derived (see int_con).
@(private)
int_reason :: proc(con: u32) -> Cref {
	return Cref(con) | LINEAR_BIT | INT_BIT
}

// int_con returns integer constraint con: the formula's int_linears first,
// then the LP's derived constraints.
@(private)
int_con :: proc(s: ^Solver, con: u32) -> ^Int_Linear {
	n := u32(len(s.formula.int_linears))
	if con < n {
		return &s.formula.int_linears[con]
	}
	return &s.lp_pool[con - n]
}

// int_sum_check propagates c from its slack, k minus its minimum activity: the
// smallest the sum can be with the bounds so far. If that's below 0, it's a
// conflict; otherwise any term that could take more than the slack is held
// back: a Boolean term is forced false, and an integer term gets a tighter
// bound, through a bound literal made for it if needed. max_range is the
// largest abs(coef) * (hi - lo) of an integer term, or more: with a slack that
// big, no integer can move. Like linear_check, only a constraint that is on
// does this, and one with a single open enforcement literal forces that
// literal false when it's over k. reason names c.
@(private)
int_sum_check :: proc(
	s: ^Solver,
	c: ^Int_Linear,
	slack: int,
	max_range: int,
	reason: Cref,
) -> Cref {
	status, open := enforcement_status(s, c.enforcement)
	switch status {
	case .Off, .Open:
		return NO_REASON
	case .Last_Open:
		if slack < 0 {
			assign(s, lit_not(open), reason)
		}
		return NO_REASON
	case .On:
	}
	if slack < 0 {
		return reason
	}
	checked := 0
	for w, i in c.weights {
		if w <= slack {
			break // largest first: every later weight fits too
		}
		checked += 1
		if lit_value(s, c.lits[i]) == .Undef {
			assign(s, lit_not(c.lits[i]), reason)
		}
	}
	s.search_work += checked + len(c.vars)
	if max_range <= slack {
		return NO_REASON // no integer term can move far enough to matter
	}
	for x, i in c.vars {
		coef := c.coefs[i]
		lb, ub := s.int_lb[x], s.int_ub[x]
		room := slack / abs(coef) // how far x may move from its best bound
		if ub - lb <= room {
			continue
		}
		d := s.formula.int_domains[x]
		want: Literal
		if coef > 0 {
			// x <= lb + room: [x >= the next value above it] is false
			above, _ := dom_next_ge(d, lb + room + 1)
			want = lit_not(int_lit_get(s, x, above))
		} else {
			// x >= ub - room
			at_least, _ := dom_next_ge(d, ub - room)
			want = int_lit_get(s, x, at_least)
		}
		// Already assigned (true, or false and not yet on the bounds): when
		// propagate reaches it, the bounds catch up and this runs again.
		if lit_value(s, want) == .Undef {
			assign(s, want, reason)
		}
	}
	return NO_REASON
}

// int_linear_explain builds the clause that explains integer linear
// constraint con, as linear_explain does: head first (unless it is
// NO_LITERAL), ¬e for every true enforcement literal e, ¬t for every true
// Boolean term t before trail position before, and for every integer term,
// the negation of the bound literal that held its bound in the sum before
// that position (none if the bound is its domain's). When head is a new bound
// of one of the integers, that integer is left out: its own bound isn't
// needed to bound it.
@(private)
int_linear_explain :: proc(s: ^Solver, con: u32, head: Literal, before: int) -> []Literal {
	buf := &s.explain_buffer
	clear(buf)
	c := int_con(s, con)
	s.search_work += (len(c.lits) + len(c.vars) + len(c.enforcement) + 7) / 8 // a quick scan: an eighth each

	// Leave out the bounded variable only when the head is its new bound. A
	// head that switched the constraint off, or held back a Boolean term,
	// needs every integer's bound, even if it is also a bound literal of one
	// of them ("if x >= 5 then x + y <= 3").
	head_x := i32(-1)
	if head != NO_LITERAL {
		append(buf, head)
		if !slice.contains(c.enforcement, lit_not(head)) &&
		   !slice.contains(c.lits, lit_not(head)) {
			head_x = s.bound_of[lit_var(head)].x
		}
	}

	for e in c.enforcement {
		if lit_value(s, e) == .True {
			append(buf, lit_not(e))
		}
	}
	for l in c.lits {
		if lit_value(s, l) == .True && s.trail_pos[lit_var(l)] < before {
			append(buf, lit_not(l))
		}
	}
	for x, i in c.vars {
		if i32(x) == head_x {
			continue
		}
		entry := s.int_ub_entry[x] if c.coefs[i] < 0 else s.int_lb_entry[x]
		for entry >= 0 && int(s.int_trail[entry].pos) >= before {
			entry = s.int_trail[entry].prev
		}
		if entry >= 0 {
			append(buf, lit_not(s.trail[s.int_trail[entry].pos]))
		}
	}

	when LOKI_CHECK {
		ensure(
			int_explanation_implied(s, c^, buf[:]),
			"loki: internal error: an integer explanation doesn't follow from its constraint",
		)
	}
	return buf[:]
}

// int_explanation_implied reports whether clause follows from c, looking at
// the clause alone, like explanation_implied: with every literal of clause
// false, the bound literals in it give each integer bounds, and if c can't
// reach k even at those bounds' best, c implies the clause.
@(private)
int_explanation_implied :: proc(s: ^Solver, c: Int_Linear, clause: []Literal) -> bool {
	for e in c.enforcement {
		if !slice.contains(clause, lit_not(e)) {
			return false
		}
	}
	sum: i128
	for l, i in c.lits {
		if slice.contains(clause, lit_not(l)) {
			sum += i128(c.weights[i])
		}
	}
	for x, i in c.vars {
		d := s.formula.int_domains[x]
		lo, hi := dom_min(d), dom_max(d)
		for q in clause {
			br := s.bound_of[lit_var(q)]
			if br.x != i32(x) {
				continue
			}
			if lit_is_neg(q) {
				lo = max(lo, br.value) // ¬q is [x >= value]
			} else {
				below, ok := dom_prev_le(d, br.value - 1) // ¬q is x < value
				if !ok {
					return true
				}
				hi = min(hi, below)
			}
		}
		if lo > hi {
			return true // the clause's negation can't happen at all
		}
		coef := i128(c.coefs[i])
		sum += coef * i128(lo) if coef > 0 else coef * i128(hi)
	}
	return sum > i128(c.k)
}

// int_pick_unfixed returns the decision for an integer variable whose bounds
// still differ. It aims at a value: its phase (a hint, or the best solution's
// value) if that's still inside the bounds; else the one the LP's last
// solution gave the variable, rounded and kept inside the bounds (CP-SAT's
// LP-guided search); else its lower bound (values low first, CP-SAT's
// default). The decision is x <= that value, or x >= it when it's the upper
// bound.
@(private)
int_pick_unfixed :: proc(s: ^Solver) -> (Literal, bool) {
	for x in 0 ..< len(s.int_lb) {
		lb, ub := s.int_lb[x], s.int_ub[x]
		if lb >= ub {
			continue
		}
		d := s.formula.int_domains[x]
		target := lb
		if phase, ok := s.int_phase[x].?; ok && lb <= phase && phase <= ub {
			target, _ = dom_prev_le(d, phase)
		} else if s.has_lp && s.lp_has_solution && s.lp_col_of_int[x] >= 0 {
			v := s.lp.x[s.lp_col_of_int[x]]
			if v > f64(lb) && v < f64(ub) {
				target, _ = dom_prev_le(d, int(math.round(v)))
				target = clamp(target, lb, ub)
			} else if v >= f64(ub) {
				target = ub
			}
		}
		at := target + 1 if target < ub else ub
		value, _ := dom_next_ge(d, at)
		l := int_lit_get(s, Int_Var(x), value)
		// Inside the bounds, a bound literal is open. If it weren't, the
		// bounds would be wrong, and deciding it would corrupt the trail.
		ensure(
			lit_value(s, l) == .Undef,
			"loki: internal error: deciding a bound literal that is set",
		)
		return lit_not(l) if target < ub else l, true
	}
	return NO_LITERAL, false
}
