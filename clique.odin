package loki

import "core:slice"

// At-most-one groups found in the clauses, for the LP (see lp_init).
//
// A binary clause (a ∨ b) says ¬a and ¬b are never both true. Over many such
// clauses, a set of literals that pairwise can't be true together is an
// at-most-one: their sum is at most 1. As rows, the LP gets one row "sum <=
// 1" where the clauses alone give it one row per pair, and the bigger row is
// stronger: three pairwise rows allow 1/2 each, a sum of 3/2; the group row
// allows 1. CP-SAT finds these in presolve and puts them in its LP the same
// way.
//
// find_cliques covers the graph's edges with maximal cliques, greedily: take
// an edge no clique covers yet, then keep adding the literal of highest
// degree that conflicts with every literal so far. Each pair ends up in at
// least one clique, so the cliques together say everything the binary
// clauses say.

// CLIQUE_WORK is how many adjacency entries find_cliques may look at, in all:
// on a huge graph it stops early, and the edges left are kept as binary
// clauses.
@(private)
CLIQUE_WORK :: 20_000_000

// Cliques is find_cliques's answer: the literals of clique i are
// lits[start[i]:start[i + 1]], and covered[c] says whether clause c is a
// binary clause some clique covers.
@(private)
Cliques :: struct {
	lits:     [dynamic]Literal,
	start:    [dynamic]int,
	covered:  []bool,
	has_long: bool, // at least one clause outside the binary graph
}

@(private)
cliques_destroy :: proc(c: ^Cliques) {
	delete(c.lits)
	delete(c.start)
	delete(c.covered)
}

// find_cliques covers the conflicts of f's binary clauses with at-most-one
// groups. work is how many adjacency entries it looked at.
@(private)
find_cliques :: proc(f: ^Formula, allocator := context.allocator) -> (out: Cliques, work: int) {
	context.allocator = allocator
	n := 2 * int(f.num_vars) // literals
	out.covered = make([]bool, len(f.clauses))
	out.start = make([dynamic]int)
	out.lits = make([dynamic]Literal)
	append(&out.start, 0)

	// The conflict graph, by literal: adj[l] are the literals that can't be
	// true with l. Edge e joins ends[2e] and ends[2e + 1].
	ends := make([dynamic]Literal)
	defer delete(ends)
	edge_clause := make([dynamic]int)
	defer delete(edge_clause)
	for c, ci in f.clauses {
		out.has_long ||= len(c) > 2
		if len(c) != 2 || lit_var(c[0]) == lit_var(c[1]) {
			continue
		}
		append(&ends, lit_not(c[0]), lit_not(c[1]))
		append(&edge_clause, ci)
	}
	if len(edge_clause) == 0 {
		return
	}
	adj_start := make([]int, n + 1)
	defer delete(adj_start)
	for l in ends {
		adj_start[int(l) + 1] += 1
	}
	for i in 0 ..< n {
		adj_start[i + 1] += adj_start[i]
	}
	adj := make([]Literal, len(ends))
	defer delete(adj)
	adj_edge := make([]int, len(ends)) // the edge each entry stands for
	defer delete(adj_edge)
	fill := make([]int, n)
	defer delete(fill)
	for e in 0 ..< len(edge_clause) {
		a, b := ends[2 * e], ends[2 * e + 1]
		pa := adj_start[int(a)] + fill[int(a)]
		fill[int(a)] += 1
		adj[pa], adj_edge[pa] = b, e
		pb := adj_start[int(b)] + fill[int(b)]
		fill[int(b)] += 1
		adj[pb], adj_edge[pb] = a, e
	}
	degree :: proc(adj_start: []int, l: Literal) -> int {
		return adj_start[int(l) + 1] - adj_start[int(l)]
	}

	edge_done := make([]bool, len(edge_clause))
	defer delete(edge_done)
	// stamp[l] == round marks l as a neighbour of everything in the clique
	// being grown, so far; in_clique the clique's own literals.
	stamp := make([]int, n)
	defer delete(stamp)
	in_clique := make([]bool, n)
	defer delete(in_clique)
	round := 0
	clique := make([dynamic]Literal)
	defer delete(clique)
	cand := make([dynamic]Literal)
	defer delete(cand)
	next := make([dynamic]Literal)
	defer delete(next)

	// Highest degree first: big cliques come from the busiest literals.
	By_Degree :: struct {
		degree: int,
		lit:    Literal,
	}
	order := make([]By_Degree, n)
	defer delete(order)
	for i in 0 ..< n {
		order[i] = {degree(adj_start, Literal(i)), Literal(i)}
	}
	slice.sort_by(order, proc(a, b: By_Degree) -> bool {
		return a.degree > b.degree || a.degree == b.degree && a.lit < b.lit
	})

	grow: for o in order {
		u := o.lit
		for p in adj_start[int(u)] ..< adj_start[int(u) + 1] {
			if work > CLIQUE_WORK {
				break grow // the edges left stay binary clauses
			}
			if edge_done[adj_edge[p]] {
				continue
			}
			v := adj[p]
			clear(&clique)
			append(&clique, u, v)
			in_clique[int(u)], in_clique[int(v)] = true, true
			// candidates: neighbours of both u and v
			round += 1
			for q in adj_start[int(v)] ..< adj_start[int(v) + 1] {
				stamp[int(adj[q])] = round
			}
			clear(&cand)
			for q in adj_start[int(u)] ..< adj_start[int(u) + 1] {
				w := adj[q]
				if stamp[int(w)] == round && !in_clique[int(w)] {
					append(&cand, w)
				}
			}
			work += degree(adj_start, u) + degree(adj_start, v)
			for len(cand) > 0 {
				best := cand[0]
				for w in cand[1:] {
					dw, db := degree(adj_start, w), degree(adj_start, best)
					if dw > db || dw == db && w < best {
						best = w
					}
				}
				append(&clique, best)
				in_clique[int(best)] = true
				// the candidates that also conflict with best
				round += 1
				for q in adj_start[int(best)] ..< adj_start[int(best) + 1] {
					stamp[int(adj[q])] = round
				}
				clear(&next)
				for w in cand {
					if stamp[int(w)] == round && !in_clique[int(w)] {
						append(&next, w)
					}
				}
				work += degree(adj_start, best) + len(cand)
				cand, next = next, cand
			}
			// every edge inside the clique is covered now
			for w in clique {
				for q in adj_start[int(w)] ..< adj_start[int(w) + 1] {
					if in_clique[int(adj[q])] {
						edge_done[adj_edge[q]] = true
					}
				}
				work += degree(adj_start, w)
			}
			for w in clique {
				in_clique[int(w)] = false
			}
			slice.sort(clique[:])
			append(&out.lits, ..clique[:])
			append(&out.start, len(out.lits))
		}
	}
	for e in 0 ..< len(edge_clause) {
		if edge_done[e] {
			out.covered[edge_clause[e]] = true
		}
	}
	return
}
