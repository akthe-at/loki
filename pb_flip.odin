package loki

import "core:slice"

// A soft clause can be satisfied by paying for one literal that occurs
// nowhere else. The CDCL solver retains the full formula. This index is
// used only to suggest a cheaper witness from a complete solution.
@(private)
PB_Flips :: struct {
	clauses:  []Clause,
	price:    []int,
	penalty:  []Literal,
	incident: [][dynamic]int,
	gain:     []int,
	blocked:  []int,
	work:     int,
}

@(private)
pb_flips_destroy :: proc(p: ^PB_Flips) {
	for rows in p.incident {delete(rows)}
	delete(p.incident)
	delete(p.price)
	delete(p.penalty)
	delete(p.gain)
	delete(p.blocked)
}

// Use the normalized objective to recognize paid literals of either sign.
// Decline repeated variables within a clause, since one flip might then
// change the number of true terms by more than one.
@(private)
pb_flips_make :: proc(t: ^PB_Tree, clauses: []Clause, objective: ^Linear) -> (p: PB_Flips) {
	n := int(t.f.num_vars)
	if len(objective.lits) == 0 {return}
	// Bound setup and the largest single update on dense instances.
	terms := 0
	for c in clauses {
		terms += len(c)
		if terms > 65536 {return}
	}
	// Store the unique clause index plus one, signed by the literal.
	// Zero means absent or shared. This avoids rescanning long clauses
	// for each objective term.
	owner := make([]int, n)
	defer delete(owner)
	seen := make([]int, n)
	defer delete(seen)
	for c, i in clauses {
		if i % 64 == 0 && pb_interrupt(t) {return}
		p.work += len(c)
		for l in c {
			v := lit_var(l)
			if seen[v] == i + 1 {return}
			owner[v] = 0
			if seen[v] == 0 {owner[v] = -(i + 1) if lit_is_neg(l) else i + 1}
			seen[v] = i + 1
		}
	}
	for l, j in objective.lits {
		id := owner[lit_var(l)]
		if id == 0 || (id < 0) != lit_is_neg(l) {continue}
		i := abs(id) - 1
		if p.price == nil {
			p.price = make([]int, len(clauses))
			p.penalty = make([]Literal, len(clauses))
			slice.fill(p.penalty, NO_LITERAL)
		}
		// Weights are decreasing. Prefer the cheapest private literal.
		p.price[i] = objective.weights[j]
		p.penalty[i] = l
	}
	if p.price == nil {return}
	p.clauses = clauses
	p.incident = make([][dynamic]int, n)
	p.gain = make([]int, n)
	p.blocked = make([]int, n)
	for c, i in clauses {
		if i % 64 == 0 && pb_interrupt(t) {pb_flips_destroy(&p); return PB_Flips{}}
		p.work += len(c)
		for l in c {if l != p.penalty[i] {append(&p.incident[lit_var(l)], i)}}
	}
	return
}

// Add or remove this clause's contribution to every one-flip gain.
// A hard clause with a sole true literal forbids flipping its variable.
// A soft clause with none pays the penalty, which any flip can recover.
@(private)
pb_flip_score :: proc(p: ^PB_Flips, i: int, bits: []bool, sign: int) {
	p.work += len(p.clauses[i])
	penalty := p.penalty[i]
	sole := NO_LITERAL
	for l in p.clauses[i] {
		if l == penalty || !lit_is_true(l, bits) {continue}
		if sole != NO_LITERAL {
			if penalty != NO_LITERAL {bits[lit_var(penalty)] = lit_is_neg(penalty)}
			return
		}
		sole = l
	}
	if penalty == NO_LITERAL {
		assert(sole != NO_LITERAL)
		p.blocked[lit_var(sole)] += sign
		return
	}
	bits[lit_var(penalty)] = (sole == NO_LITERAL) != lit_is_neg(penalty)
	if sole != NO_LITERAL {
		p.gain[lit_var(sole)] -= sign * p.price[i]
	} else {
		for l in p.clauses[i] {if l != penalty {p.gain[lit_var(l)] += sign * p.price[i]}}
	}
}

@(private)
pb_improve :: proc(t: ^PB_Tree, p: ^PB_Flips, objective: ^Linear, bits: []bool) {
	if p.price == nil || pb_interrupt(t) {return}
	slice.fill(p.gain, 0)
	slice.fill(p.blocked, 0)
	for l, i in objective.lits {
		w := objective.weights[i]
		p.gain[lit_var(l)] = w if lit_is_true(l, bits) else -w
	}
	for _, i in p.clauses {
		if i % 64 == 0 && pb_interrupt(t) {return}
		pb_flip_score(p, i, bits, 1)
	}
	// The cap only limits heuristic work. CDCL still searches every
	// assignment that could improve on the verified incumbent.
	for step in 0 ..< 12 {
		p.work += len(bits)
		if pb_interrupt(t) {return}
		best, gain := -1, 0
		for g, j in p.gain {
			if g > gain && p.blocked[j] == 0 && len(p.incident[j]) > 0 {best, gain = j, g}
		}
		if best < 0 {break}
		for i in p.incident[best] {pb_flip_score(p, i, bits, -1)}
		bits[best] = !bits[best]
		p.gain[best] = -p.gain[best]
		for i in p.incident[best] {pb_flip_score(p, i, bits, 1)}
	}
	if !pb_interrupt(t) {pb_offer(t, bits)}
}
