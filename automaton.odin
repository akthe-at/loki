package loki

// Automaton_Transition consumes value and moves from one state to another.
Automaton_Transition :: struct {
	from:  int,
	value: int,
	to:    int,
}

// add_automaton requires vars to spell a path from start to a state in accepting.
// State IDs are in 0..<state_count. See LOKI-016 for the full contract.
add_automaton :: proc(
	m: ^Model,
	vars: []Int_Var,
	state_count: int,
	start: int,
	accepting: []int,
	transitions: []Automaton_Transition,
) {
	if state_count <= 0 {
		panic("loki: add_automaton: state_count must be positive")
	}
	if start < 0 || start >= state_count {
		panic("loki: add_automaton: start out of range")
	}
	for q in accepting {
		if q < 0 || q >= state_count {
			panic("loki: add_automaton: accepting state out of range")
		}
	}
	for edge in transitions {
		if edge.from < 0 || edge.from >= state_count {
			panic("loki: add_automaton: edge.from out of range")
		}
		if edge.to < 0 || edge.to >= state_count {
			panic("loki: add_automaton: edge.to out of range")
		}
	}
	for x in vars {
		if int(x) >= len(m.formula.int_domains) {
			panic("loki: add_automaton: variable handle out of range")
		}
	}

	n := len(vars)
	// Adjacent transitions share the state at the boundary between them.
	states := make([]Literal, (n + 1) * state_count)
	defer delete(states)

	for i in 0 ..= n {
		base := i * state_count
		row := states[base:base + state_count]
		for j in 0 ..< len(row) {
			row[j] = new_bool_var(m)
		}
		add_exactly_one(m, row)
	}

	add_clause(m, states[start])
	finals := make([]Literal, len(accepting))
	defer delete(finals)

	for q, k in accepting {
		finals[k] = states[n * state_count + q]
	}

	add_clause(m, ..finals)

	choices := make([]Literal, len(transitions))
	defer delete(choices)

	for i in 0 ..< n {
		for j in 0 ..< len(transitions) {
			choices[j] = new_bool_var(m)
			edge := transitions[j]
			// Choosing this edge forces its source, input value and destination.
			unused := lit_not(choices[j])
			add_clause(m, unused, states[i * state_count + edge.from])
			add_clause(m, unused, int_eq(m, vars[i], edge.value))
			add_clause(m, unused, states[(i + 1) * state_count + edge.to])
		}
		add_exactly_one(m, choices)
	}
}
