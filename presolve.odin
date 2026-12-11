package loki

import "core:slice"
import "core:time"

// Formula_Size counts stored Boolean and integer IDs and row terms, including
// enforcement literals. Unit clauses retain the original IDs of fixed Booleans.
Formula_Size :: struct {
	booleans, integers, clauses, linears, int_linears, terms: int,
}

formula_size :: proc(f: ^Formula) -> (size: Formula_Size) {
	size = {
		int(f.num_vars),
		len(f.int_domains),
		len(f.clauses),
		len(f.linears),
		len(f.int_linears),
		0,
	}
	for c in f.clauses {
		size.terms += len(c)
	}
	for c in f.linears {
		size.terms += len(c.lits) + len(c.enforcement)
	}
	for c in f.int_linears {
		size.terms += len(c.lits) + len(c.vars) + len(c.enforcement)
	}
	return
}

Presolve_Report :: struct {
	before, after:                        Formula_Size,
	fixed, probes, implications, cliques: int,
	work:                                 f64,
	wall:                                 time.Duration,
}

// Probe both values at the root. A failed value forces its opposite. A
// literal inferred on both branches also holds at the root. For a successful
// probe keep at most one shortcut through a long clause, so transitively
// implied binaries do not swamp the clique graph.
@(private)
presolve_probe :: proc(
	s: ^Solver,
	implies: ^[dynamic][2]Literal,
	report: ^Presolve_Report,
) -> bool {
	positive := make([]int, s.formula.num_vars)
	defer delete(positive)
	inferred: [dynamic]Literal
	defer delete(inferred)
	for v in 0 ..< s.formula.num_vars {
		if limit_reached(s) {
			break
		}
		s.search_work += 1
		if s.values[v] != .Undef {
			continue
		}
		clear(&inferred)
		stamp := int(v) + 1
		for decision in ([2]Literal{lit_pos(Var(v)), lit_not(lit_pos(Var(v)))}) {
			root := len(s.trail)
			new_decision_level(s)
			assign(s, decision, NO_REASON)
			report.probes += 1
			conflict := propagate(s) != NO_REASON
			if !conflict && s.qhead < len(s.trail) {
				backtrack(s, 0)
				return true
			}
			if conflict {
				append(&inferred, lit_not(decision))
			} else {
				shortcut: Maybe(Literal)
				for l in s.trail[root + 1:] {
					w := lit_var(l)
					if u32(w) >= s.formula.num_vars {
						continue
					}
					key := -stamp if lit_is_neg(l) else stamp
					if !lit_is_neg(decision) {
						positive[w] = key
					} else if positive[w] == key {
						append(&inferred, l)
					}
					r := s.reasons[w]
					if shortcut == nil &&
					   r != NO_REASON &&
					   r & LINEAR_BIT == 0 &&
					   len(clause_lits(s, r)) > 2 {
						shortcut = l
					}
				}
				s.search_work += len(s.trail) - root
				if l, ok := shortcut.?; ok {
					edge := [2]Literal{lit_not(decision), l}
					if edge[0] > edge[1] {
						edge[0], edge[1] = edge[1], edge[0]
					}
					append(implies, edge)
				}
			}
			backtrack(s, 0)
			if conflict {
				break
			}
		}
		for l in inferred {
			switch lit_value(s, l) {
			case .False:
				return false
			case .True:
			case .Undef:
				assign(s, l, NO_REASON)
			}
		}
		if propagate(s) != NO_REASON {
			return false
		}
		// In particular, never start another probe on an interrupted root trail.
		if s.qhead < len(s.trail) {
			break
		}
	}
	return true
}

// presolve_terms substitutes the root Boolean values. In particular, the
// objective's slack row keeps its original coordinate system: each fixed
// true term subtracts its weight from k, and the caller keeps the same low
// when translating a slack bound back to an objective bound.
@(private)
presolve_terms :: proc(
	s: ^Solver,
	lits: []Literal,
	weights: []int,
	k: int,
) -> (
	[]Literal,
	[]int,
	int,
	int,
) {
	out_lits := make([dynamic]Literal, 0, len(lits))
	out_weights := make([dynamic]int, 0, len(lits))
	rhs := k
	total := 0
	for l, i in lits {
		w := weights[i]
		switch lit_value(s, l) {
		case .True:
			rhs -= w
		case .False:
		case .Undef:
			append(&out_lits, l)
			append(&out_weights, w)
			total += w
		}
	}
	return out_lits[:], out_weights[:], rhs, total
}

@(private)
presolve_enforcement :: proc(s: ^Solver, original: []Literal) -> (open: []Literal, enabled: bool) {
	lits := make([dynamic]Literal, 0, len(original))
	for l in original {
		switch lit_value(s, l) {
		case .False:
			delete(lits)
			return nil, false
		case .True:
		case .Undef:
			if !slice.contains(lits[:], l) {
				append(&lits, l)
			}
		}
	}
	return lits[:], true
}

@(private)
presolve_clause :: proc(
	f: ^Formula,
	s: ^Solver,
	lits: []Literal,
	buffer: ^[dynamic]Literal,
) -> bool {
	clear(buffer)
	for l in lits {
		switch lit_value(s, l) {
		case .True:
			return false
		case .False:
		case .Undef:
			if slice.contains(buffer[:], lit_not(l)) {
				return false
			}
			if !slice.contains(buffer[:], l) {
				append(buffer, l)
			}
		}
	}
	append(&f.clauses, slice.clone(buffer[:]))
	return true
}

// Replace the covered binaries with equivalent at-most-one rows. Each edge
// left outside the clique work limit remains a clause. Two-literal cliques
// remain binary so the Boolean solver keeps its cheaper binary watches.
@(private)
presolve_cliques :: proc(f: ^Formula, report: ^Presolve_Report) -> int {
	cliques, work := find_cliques(f)
	defer cliques_destroy(&cliques)
	kept := 0
	for c, ci in f.clauses {
		if cliques.covered[ci] {
			delete(c)
		} else {
			f.clauses[kept] = c
			kept += 1
		}
	}
	resize(&f.clauses, kept)
	for i in 0 ..< len(cliques.start) - 1 {
		lits := cliques.lits[cliques.start[i]:cliques.start[i + 1]]
		if len(lits) == 2 {
			c := [2]Literal{lit_not(lits[0]), lit_not(lits[1])}
			append(&f.clauses, slice.clone(c[:]))
			continue
		}
		weights := make([]int, len(lits))
		slice.fill(weights, 1)
		append(&f.linears, Linear{lits = slice.clone(lits), weights = weights, k = 1})
		report.cliques += 1
	}
	return work
}

// formula_presolve returns an equivalent, independently owned formula.
// Boolean and integer IDs are preserved, including fixed Booleans represented
// by unit clauses. The pass only uses unconditional deductions, so any
// assumptions and hints still refer to the same literals. Stop and deadline
// may cut probing short. The remaining cleanup uses deductions made so far.
formula_presolve :: proc(
	original: ^Formula,
	allocator := context.allocator,
	deadline: time.Tick = {},
	stop: ^bool = nil,
	work_budget: f64 = 0,
) -> (
	reduced: Formula,
	report: Presolve_Report,
) {
	start := time.tick_now()
	context.allocator = allocator
	report.before = formula_size(original)
	reduced = Formula {
		num_vars    = original.num_vars,
		clauses     = make([dynamic]Clause, allocator),
		linears     = make([dynamic]Linear, allocator),
		int_domains = make([dynamic][]Interval, allocator),
		int_lits    = make([dynamic]Int_Lit, allocator),
		int_linears = make([dynamic]Int_Linear, allocator),
	}
	for d in original.int_domains {
		append(&reduced.int_domains, slice.clone(d))
	}
	append(&reduced.int_lits, ..original.int_lits[:])
	reduced.int_maxes = make([dynamic]Int_Max, allocator)
	for c in original.int_maxes {
		append(&reduced.int_maxes, Int_Max{c.target, slice.clone(c.inputs), c.guard})
	}

	if len(original.int_all_differents) > 0 {
		reduced.int_all_differents = make([dynamic]Int_All_Different, allocator)
		for c in original.int_all_differents {
			append(
				&reduced.int_all_differents,
				Int_All_Different{slice.clone(c.vars, allocator), c.guard},
			)
		}
	}

	s := solver_make(original)
	s.phase_saving = false
	s.deadline, s.stop = deadline, stop
	s.work_end = min(0.1, work_budget) if work_budget > 0 else 0.1
	s.limits_armed = true
	work := report.before.terms
	implies: [dynamic][2]Literal
	defer delete(implies)
	if s.proven_unsat ||
	   propagate(&s) != NO_REASON ||
	   s.qhead == len(s.trail) && !presolve_probe(&s, &implies, &report) {
		append(&reduced.clauses, nil)
	} else {
		work += presolve_rewrite(&reduced, &s, implies[:], &report)
	}
	report.after = formula_size(&reduced)
	report.work = f64(work + s.search_work) * SEARCH_WORK_SECONDS
	solver_destroy(&s)
	report.wall = time.tick_since(start)
	return
}

@(private)
presolve_rewrite :: proc(
	reduced: ^Formula,
	s: ^Solver,
	implies: [][2]Literal,
	report: ^Presolve_Report,
) -> int {
	original := s.formula
	for l in s.trail {
		if u32(lit_var(l)) < original.num_vars {
			unit := make([]Literal, 1)
			unit[0] = l
			append(&reduced.clauses, unit)
			report.fixed += 1
		}
	}
	buffer: [dynamic]Literal
	defer delete(buffer)
	for c in original.clauses {
		presolve_clause(reduced, s, c, &buffer)
	}
	slice.sort_by(implies[:], proc(a, b: [2]Literal) -> bool {
		return a[0] < b[0] || a[0] == b[0] && a[1] < b[1]
	})
	for &edge, i in implies {
		if (i == 0 || edge != implies[i - 1]) &&
		   lit_value(s, edge[0]) == .Undef &&
		   lit_value(s, edge[1]) == .Undef &&
		   presolve_clause(reduced, s, edge[:], &buffer) {
			report.implications += 1
		}
	}
	for c in original.linears {
		enforcement, enabled := presolve_enforcement(s, c.enforcement)
		if !enabled {
			continue
		}
		lits, weights, k, total := presolve_terms(s, c.lits, c.weights, c.k)
		if total <= k {
			delete(lits)
			delete(weights)
			delete(enforcement)
			continue
		}
		if k < 0 {
			clear(&buffer)
			for e in enforcement {
				append(&buffer, lit_not(e))
			}
			append(&reduced.clauses, slice.clone(buffer[:]))
			delete(lits)
			delete(weights)
			delete(enforcement)
			continue
		}
		if len(lits) >= 2 &&
		   k >= weights[0] &&
		   k < weights[len(weights) - 1] + weights[len(weights) - 2] {
			// Feed unconditional binary conflicts into clique discovery.
			if len(lits) == 2 && len(enforcement) == 0 {
				lits[0], lits[1] = lit_not(lits[0]), lit_not(lits[1])
				append(&reduced.clauses, lits)
				delete(weights)
				delete(enforcement)
				continue
			}
			slice.fill(weights, 1)
			k = 1
		}
		append(&reduced.linears, Linear{lits, weights, k, enforcement})
	}
	for c in original.int_linears {
		enforcement, enabled := presolve_enforcement(s, c.enforcement)
		if !enabled {
			continue
		}
		lits, weights, k, _ := presolve_terms(s, c.lits, c.weights, c.k)
		append(
			&reduced.int_linears,
			Int_Linear{lits, weights, slice.clone(c.vars), slice.clone(c.coefs), k, enforcement},
		)
	}
	return presolve_cliques(reduced, report)
}
