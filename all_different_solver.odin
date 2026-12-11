package loki

import "core:slice"

@(private)
Int_All_Different :: struct {
	vars:  []Int_Var,
	guard: Literal,
}

@(private)
all_diff_add :: proc(m: ^Model, vars: []Int_Var) {
	cs := &m.formula.int_all_differents
	if cs.allocator.procedure == nil {
		cs^ = make([dynamic]Int_All_Different, clause_allocator(&m.formula))
	}

	owned_vars := slice.clone(vars, cs.allocator)
	guard := NO_LITERAL
	if m.in_rule {
		guard = m.rules[len(m.rules) - 1].label
	}

	append(cs, Int_All_Different{vars = owned_vars, guard = guard})
}

@(private)
ALL_DIFF_REASON :: Cref(max(u32) - 5)

@(private)
all_diff_init :: proc(s: ^Solver) -> bool {
	if len(s.formula.int_all_differents) == 0 {
		return true
	}
	s.all_diff_reasons = make([dynamic][]Literal, len(s.values), s.allocator)
	for &c in s.formula.int_all_differents {
		if all_diff_check(s, &c) != NO_REASON {
			return false
		}
	}
	return true
}

@(private)
all_diff_destroy :: proc(s: ^Solver) {
	for reason in s.all_diff_reasons {
		delete(reason, s.allocator)
	}
	delete(s.all_diff_reasons)
	delete(s.all_diff_conflict, s.allocator)
}

@(private)
all_diff_wake :: proc(s: ^Solver, p: Literal) -> Cref {
	x := s.bound_of[lit_var(p)].x
	for &c in s.formula.int_all_differents {
		s.search_work += 1 + len(c.vars)
		if p == c.guard || (x >= 0 && slice.contains(c.vars, Int_Var(x))) {
			if conflict := all_diff_check(s, &c); conflict != NO_REASON {
				return conflict
			}
		}
	}
	return NO_REASON
}

// Original domain bounds need no literal. Other bounds come from the
// processed trail, so they precede the head of the inference.
@(private)
all_diff_add_bound :: proc(s: ^Solver, entry: i32) {
	if entry >= 0 {
		append(&s.explain_buffer, lit_not(s.trail[s.int_trail[entry].pos]))
	}
}

@(private)
all_diff_check :: proc(s: ^Solver, c: ^Int_All_Different) -> Cref {
	if c.guard != NO_LITERAL &&
	   (lit_value(s, c.guard) != .True || s.trail_pos[lit_var(c.guard)] >= s.qhead) {
		return NO_REASON
	}

	bounds := make([]Interval, len(c.vars), s.allocator)
	defer delete(bounds, s.allocator)
	for x, i in c.vars {
		bounds[i] = {s.int_lb[x], s.int_ub[x]}
	}
	s.search_work += len(bounds)
	step := all_diff_scan(bounds, &s.search_work)
	if step.kind == .None {
		return NO_REASON
	}

	head := NO_LITERAL
	if step.kind != .Conflict {
		x := c.vars[step.input]
		threshold := step.hall.hi + 1 if step.kind == .Raise_Lower else step.hall.lo
		value, ok := dom_next_ge(s.formula.int_domains[x], threshold)
		// The scan only moves a bound when the opposite endpoint permits it.
		assert(ok)
		head = int_lit_get(s, x, value)
		if step.kind == .Lower_Upper {
			head = lit_not(head)
		}
		if lit_value(s, head) == .True {
			// A pending assignment will wake this constraint once processed.
			return NO_REASON
		}
	}

	// Save the explanation now. Subsequent deductions can strengthen the
	// bounds, including as a consequence of the head itself.
	clear(&s.explain_buffer)
	if head != NO_LITERAL {
		append(&s.explain_buffer, head)
	}
	if c.guard != NO_LITERAL {
		append(&s.explain_buffer, lit_not(c.guard))
	}
	for b, i in bounds {
		if b.lo >= step.hall.lo && b.hi <= step.hall.hi {
			x := c.vars[i]
			all_diff_add_bound(s, s.int_lb_entry[x])
			all_diff_add_bound(s, s.int_ub_entry[x])
		}
	}
	if step.kind == .Raise_Lower {
		all_diff_add_bound(s, s.int_lb_entry[c.vars[step.input]])
	} else if step.kind == .Lower_Upper {
		all_diff_add_bound(s, s.int_ub_entry[c.vars[step.input]])
	}

	reason := slice.clone(s.explain_buffer[:], s.allocator)
	if head == NO_LITERAL || lit_value(s, head) == .False {
		delete(s.all_diff_conflict, s.allocator)
		s.all_diff_conflict = reason
		return ALL_DIFF_REASON
	}
	slot := &s.all_diff_reasons[lit_var(head)]
	delete(slot^, s.allocator)
	slot^ = reason
	assign(s, head, ALL_DIFF_REASON)
	return NO_REASON
}
