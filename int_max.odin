package loki

import "core:slice"

// Set this to false to compare with the encoding over linear constraints.
LOKI_NATIVE_LIN_MAX :: #config(LOKI_NATIVE_LIN_MAX, true)

@(private)
Max_View :: struct {
	x:    Int_Var,
	sign: int,
}

@(private)
Int_Max :: struct {
	target: Max_View,
	inputs: []Max_View,
	guard:  Literal,
}

@(private)
MAX_REASON :: Cref(max(u32) - 4)

@(private)
Max_Reason_Kind :: enum {
	Target_Upper,
	Only_Candidate,
	Conflict,
}

@(private)
Max_Reason :: struct {
	con:       int,
	kind:      Max_Reason_Kind,
	candidate: int,
}

@(private)
max_add :: proc(m: ^Model, target: Max_View, inputs: []Max_View) {
	cs := &m.formula.int_maxes
	if cs.allocator.procedure == nil {
		cs^ = make([dynamic]Int_Max, clause_allocator(&m.formula))
	}
	unique: [dynamic]Max_View
	defer delete(unique)
	for input in inputs {
		if !slice.contains(unique[:], input) {
			append(&unique, input)
		}
	}
	guard := NO_LITERAL
	if m.in_rule {
		guard = m.rules[len(m.rules) - 1].label
	}
	append(cs, Int_Max{target, slice.clone(unique[:], cs.allocator), guard})
}

@(private)
max_init :: proc(s: ^Solver) -> bool {
	if len(s.formula.int_maxes) == 0 {
		return true
	}
	a := s.allocator
	s.max_var_watches = make([][dynamic]int, len(s.int_lb), a)
	s.max_guard_watches = make([][dynamic]int, 2 * int(s.formula.num_vars), a)
	s.max_reasons = make([dynamic]Max_Reason, len(s.values), a)
	for c, i in s.formula.int_maxes {
		max_watch_var(s, c.target.x, i)
		for input in c.inputs {
			max_watch_var(s, input.x, i)
		}
		if c.guard != NO_LITERAL {
			ids := &s.max_guard_watches[c.guard]
			if ids.allocator.procedure == nil {
				ids^ = make([dynamic]int, a)
			}
			append(ids, i)
		}
	}
	for _, i in s.formula.int_maxes {
		if max_check(s, i) != NO_REASON {
			return false
		}
	}
	return true
}

@(private)
max_watch_var :: proc(s: ^Solver, x: Int_Var, i: int) {
	ids := &s.max_var_watches[x]
	if ids.allocator.procedure == nil {
		ids^ = make([dynamic]int, s.allocator)
	}
	if len(ids) == 0 || ids[len(ids) - 1] != i {
		append(ids, i)
	}
}

@(private)
max_destroy :: proc(s: ^Solver) {
	for ids in s.max_var_watches {
		delete(ids)
	}
	for ids in s.max_guard_watches {
		delete(ids)
	}
	delete(s.max_var_watches, s.allocator)
	delete(s.max_guard_watches, s.allocator)
	delete(s.max_reasons)
}

@(private)
max_wake :: proc(s: ^Solver, p: Literal) -> Cref {
	br := s.bound_of[lit_var(p)]
	if br.x >= 0 {
		for con in s.max_var_watches[br.x] {
			if conflict := max_check(s, con); conflict != NO_REASON {
				return conflict
			}
		}
	}
	if int(p) < len(s.max_guard_watches) {
		for con in s.max_guard_watches[p] {
			if conflict := max_check(s, con); conflict != NO_REASON {
				return conflict
			}
		}
	}
	return NO_REASON
}

@(private)
max_push :: proc(s: ^Solver, head: Literal, why: Max_Reason) {
	if head != NO_LITERAL && lit_value(s, head) == .Undef {
		s.max_reasons[lit_var(head)] = why
		assign(s, head, MAX_REASON)
	}
}

@(private)
max_view_bounds :: proc(s: ^Solver, view: Max_View) -> (lo, hi: int) {
	lo = s.int_lb[view.x]
	hi = s.int_ub[view.x]

	if view.sign == -1 {
		return -hi, -lo
	}

	return lo, hi
}

@(private)
max_upper_literal :: proc(s: ^Solver, view: Max_View, cap: int) -> Literal {
	_, hi := max_view_bounds(s, view)
	if cap >= hi {
		return NO_LITERAL
	}
	if view.sign == -1 {
		value, _ := dom_next_ge(s.formula.int_domains[view.x], -cap)
		return int_lit_get(s, view.x, value)
	}

	value, _ := dom_next_ge(s.formula.int_domains[view.x], cap + 1)
	return lit_not(int_lit_get(s, view.x, value))

}

@(private)
max_check :: proc(s: ^Solver, con: int) -> Cref {
	c := &s.formula.int_maxes[con]
	if c.guard != NO_LITERAL {
		if lit_value(s, c.guard) != .True || s.trail_pos[lit_var(c.guard)] >= s.qhead {
			return NO_REASON
		}
	}
	target_lo, _ := max_view_bounds(s, c.target)
	largest_input := min(int)
	candidate_count: int
	candidate_index: int
	for input, i in c.inputs {
		_, input_hi := max_view_bounds(s, input)
		if input_hi > largest_input {
			largest_input = input_hi
		}
		if input_hi >= target_lo {
			candidate_count += 1
			candidate_index = i
		}
	}
	s.search_work += len(c.inputs)

	if candidate_count == 0 {
		s.max_conflict = Max_Reason {
			con  = con,
			kind = .Conflict,
		}
		return MAX_REASON
	}

	head := max_upper_literal(s, c.target, largest_input)
	max_push(s, head, Max_Reason{con = con, kind = .Target_Upper})

	if candidate_count == 1 {
		survivor := c.inputs[candidate_index]
		survivor.sign = -survivor.sign
		head := max_upper_literal(s, survivor, -target_lo)
		max_push(
			s,
			head,
			Max_Reason{con = con, kind = .Only_Candidate, candidate = candidate_index},
		)
	}

	return NO_REASON
}

@(private)
max_add_bound_reason :: proc(s: ^Solver, view: Max_View, upper: bool, before: int) {
	underlying_upper := upper != (view.sign < 0)
	entry := s.int_ub_entry[view.x] if underlying_upper else s.int_lb_entry[view.x]
	for entry >= 0 && int(s.int_trail[entry].pos) >= before {
		entry = s.int_trail[entry].prev
	}
	if entry >= 0 {
		negated_bound := lit_not(s.trail[s.int_trail[entry].pos])
		if !slice.contains(s.explain_buffer[:], negated_bound) {
			append(&s.explain_buffer, negated_bound)
		}
	}
}

@(private)
max_explain :: proc(s: ^Solver, why: Max_Reason, head: Literal, before: int) -> []Literal {
	c := s.formula.int_maxes[why.con]
	buf := &s.explain_buffer
	clear(buf)
	if head != NO_LITERAL {
		append(buf, head)
	}
	if c.guard != NO_LITERAL {
		append(buf, lit_not(c.guard))
	}
	if why.kind != .Target_Upper {
		max_add_bound_reason(s, c.target, false, before)
	}
	for input, i in c.inputs {
		if why.kind == .Only_Candidate && i == why.candidate {
			continue
		}
		max_add_bound_reason(s, input, true, before)
	}
	when LOKI_CHECK {
		ensure(
			max_reason_implied(s, c, buf[:]),
			"loki: internal error: a max explanation doesn't follow from its constraint",
		)
	}
	return buf[:]
}

@(private)
max_reason_implied :: proc(s: ^Solver, c: Int_Max, clause: []Literal) -> bool {
	if c.guard != NO_LITERAL && !slice.contains(clause, lit_not(c.guard)) {
		return false
	}

	// Rebuild the view's bounds under the assumption that the clause is false.
	falsified_bounds :: proc(s: ^Solver, view: Max_View, clause: []Literal) -> (int, int, bool) {
		d := s.formula.int_domains[view.x]
		lo, hi := dom_min(d), dom_max(d)
		for q in clause {
			br := s.bound_of[lit_var(q)]
			if br.x != i32(view.x) {
				continue
			}
			if lit_is_neg(q) {
				lo = max(lo, br.value)
			} else {
				below, ok := dom_prev_le(d, br.value - 1)
				if !ok {
					return 0, 0, false
				}
				hi = min(hi, below)
			}
		}
		if view.sign < 0 {
			return -hi, -lo, lo <= hi
		}
		return lo, hi, lo <= hi
	}

	target_lo, _, ok := falsified_bounds(s, c.target, clause)
	if !ok {
		return true
	}
	largest_input := min(int)
	for input in c.inputs {
		_, input_hi, input_ok := falsified_bounds(s, input, clause)
		if !input_ok {
			return true
		}
		largest_input = max(largest_input, input_hi)
	}
	return target_lo > largest_input
}
