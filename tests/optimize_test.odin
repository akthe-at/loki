package tests

import loki ".."
import "core:testing"


// PETERSEN is the Petersen graph: 10 vertices, 15 edges. Its smallest vertex
// cover has 6 vertices, and its largest independent set 4.
PETERSEN := [15][2]int {
	{0, 1},
	{1, 2},
	{2, 3},
	{3, 4},
	{4, 0}, // outer 5-cycle
	{5, 7},
	{7, 9},
	{9, 6},
	{6, 8},
	{8, 5}, // inner pentagram
	{0, 5},
	{1, 6},
	{2, 7},
	{3, 8},
	{4, 9}, // spokes
}

// cover_model makes one variable per vertex ("in the cover") and one clause
// per edge (at least one end is in the cover).
@(private = "file")
cover_model :: proc(m: ^loki.Model, n: int, edges: [][2]int) -> []loki.Literal {
	in_cover := make([]loki.Literal, n)
	for &v in in_cover {
		v = loki.new_bool_var(m)
	}
	for e in edges {
		loki.add_clause(m, in_cover[e[0]], in_cover[e[1]])
	}
	return in_cover
}

@(test)
min_vertex_cover :: proc(t: ^testing.T) {
	cases := []struct {
		name:  string,
		n:     int,
		edges: [][2]int,
		want:  int,
	} {
		{"no edges", 3, nil, 0},
		{"one edge", 2, {{0, 1}}, 1},
		{"triangle", 3, {{0, 1}, {1, 2}, {2, 0}}, 2},
		{"5-cycle", 5, {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}}, 3},
		{"Petersen", 10, PETERSEN[:], 6},
	}
	for c in cases {
		m: loki.Model
		defer loki.model_destroy(&m)
		in_cover := cover_model(&m, c.n, c.edges)
		defer delete(in_cover)

		result, cost, solution := loki.model_minimize(&m, {lits = in_cover})
		defer delete(solution)
		testing.expectf(t, result == .Sat, "%s: got %v", c.name, result)
		testing.expectf(t, cost == c.want, "%s: cost %d, want %d", c.name, cost, c.want)

		// the solution is a cover, and it has that many vertices
		size := 0
		for v in in_cover {
			if loki.lit_is_true(v, solution) {
				size += 1
			}
		}
		testing.expectf(
			t,
			size == cost,
			"%s: solution has %d vertices, cost says %d",
			c.name,
			size,
			cost,
		)
		for e in c.edges {
			ok :=
				loki.lit_is_true(in_cover[e[0]], solution) ||
				loki.lit_is_true(in_cover[e[1]], solution)
			testing.expectf(t, ok, "%s: edge %v is not covered", c.name, e)
		}
	}
}

// A model with no solution has no optimum either.
@(test)
minimize_unsat_model :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_bool_var(&m)
	loki.add_clause(&m, x)
	loki.add_clause(&m, loki.lit_not(x))

	lits := [1]loki.Literal{x}
	result, _, solution := loki.model_minimize(&m, {lits = lits[:]})
	testing.expect_value(t, result, loki.Result.Unsat)
	testing.expect(t, solution == nil, "an Unsat model has no solution")
}
