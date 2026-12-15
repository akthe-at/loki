package capi

import loki ".."

// Four possible Boolean variables per equality, plus at most one counter
// variable per entry. Count before modifying the model, even for wide domains.
@(export)
loki_add_all_different :: proc "c" (h: ^Handle, vars: [^]i32, n: i32) -> i32 {
	context = capi_context()
	if h == nil {return ERR_NULL}
	begin(h)
	xs, code := read_int_vars(h, #procedure, vars, n)
	if code != OK {return code}
	defer delete(xs)
	if n > 1 {
		entries: i128
		for x in xs {
			for r in h.model.formula.int_domains[x] {
				entries += i128(r.hi) - i128(r.lo) + 1
			}
		}
		if entries * 5 > i128(max(i32)) - i128(h.model.formula.num_vars) {
			return fail(h, ERR_LIMIT, #procedure, "too many domain values")
		}
	}
	forget_solution(h)
	loki.add_all_different(&h.model, xs)
	return OK
}

@(private)
Transition :: struct {
	from:  i32,
	value: i64,
	to:    i32,
}
#assert(size_of(Transition) == 24)
#assert(offset_of(Transition, value) == 8)

@(export)
loki_add_automaton :: proc "c" (
	h: ^Handle,
	vars: [^]i32,
	n, state_count, start: i32,
	accepting: [^]i32,
	n_accepting: i32,
	transitions: [^]Transition,
	n_transitions: i32,
) -> i32 {
	context = capi_context()
	if h == nil {return ERR_NULL}
	begin(h)
	if n < 0 || n_accepting < 0 || n_transitions < 0 {
		return fail(h, ERR_COUNT, #procedure, "negative array length")
	}
	if (vars == nil && n > 0) ||
	   (accepting == nil && n_accepting > 0) ||
	   (transitions == nil && n_transitions > 0) {
		return fail(h, ERR_NULL, #procedure, "missing automaton array")
	}
	if state_count <= 0 || start < 0 || start >= state_count {
		return fail(h, ERR_ARGUMENT, #procedure, "invalid state count or start state")
	}
	// Each state and transition choice needs a variable and possibly a
	// counter entry. Each transition also consumes one integer equality.
	states := (i128(n) + 1) * i128(state_count)
	choices := i128(n) * i128(n_transitions)
	if 2 * states + 6 * choices > i128(max(i32)) - i128(h.model.formula.num_vars) {
		return fail(h, ERR_LIMIT, #procedure, "automaton too large")
	}
	xs, code := read_int_vars(h, #procedure, vars, n)
	if code != OK {return code}
	defer delete(xs)
	finals := make([]int, n_accepting)
	defer delete(finals)
	for q, i in accepting[:n_accepting] {
		if q < 0 || q >= state_count {
			return fail(h, ERR_ARGUMENT, #procedure, "invalid accepting state %d", q)
		}
		finals[i] = int(q)
	}
	edges := make([]loki.Automaton_Transition, n_transitions)
	defer delete(edges)
	for e, i in transitions[:n_transitions] {
		if e.from < 0 || e.from >= state_count || e.to < 0 || e.to >= state_count {
			return fail(h, ERR_ARGUMENT, #procedure, "invalid state in transition %d", i)
		}
		edges[i] = {int(e.from), int(e.value), int(e.to)}
	}
	forget_solution(h)
	loki.add_automaton(&h.model, xs, int(state_count), int(start), finals, edges)
	return OK
}
