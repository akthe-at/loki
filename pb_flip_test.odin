#+private
package loki

import "core:math/rand"
import "core:testing"

// Flipping x saves five but costs two. The second flip then saves two
// and costs one, unless it would violate the hard clause !y OR z.
@(test)
pb_flip_chain :: proc(test: ^testing.T) {
	for allow in ([]bool{false, true}) {
		m: Model
		defer model_destroy(&m)
		x, y, z := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
		a, b, c := new_bool_var(&m), lit_not(new_bool_var(&m)), new_bool_var(&m)
		add_clause(&m, x, a)
		add_clause(&m, lit_not(x), y, b)
		add_clause(&m, lit_not(y), c)
		add_clause(&m, lit_not(y), z)
		g := Goal {
			lits    = {a, b, c},
			weights = {5, 2, 1},
		}
		row := Linear {
			lits    = g.lits,
			weights = g.weights,
			k       = 8,
		}
		search: Search
		tree := PB_Tree {
			search    = &search,
			allocator = context.allocator,
			f         = m.formula,
			goal      = g,
			cost      = max(int),
		}
		defer delete(tree.best)
		p := pb_flips_make(&tree, m.formula.clauses[:], &row)
		defer pb_flips_destroy(&p)
		bits := []bool{false, false, allow, true, true, false}
		pb_offer(&tree, bits)
		testing.expect_value(test, tree.cost, 5)
		pb_improve(&tree, &p, &row, bits)
		testing.expect_value(test, tree.cost, 1 if allow else 2)
		testing.expect(test, bits[0] && bits[1] == allow && !bits[3])
		testing.expect(test, formula_satisfied(m.formula, tree.best))
		testing.expect_value(test, search.solutions, 2)
	}
}

// Compare both directions against enumeration, including hard clauses,
// complemented penalties, repeated objective terms and infeasibility.
@(test)
pb_flip_exact :: proc(test: ^testing.T) {
	rand.reset(41241)
	for trial in 0 ..< 180 {
		m: Model
		defer model_destroy(&m)
		x: [4]Literal
		for &l in x {l = new_bool_var(&m)}
		add_clause(&m, x[0], x[1])
		add_clause(&m, lit_not(x[0]), x[2])
		if trial % 8 == 0 {add_clause(&m, lit_not(x[1])); add_clause(&m, lit_not(x[2]))}
		lits: [12]Literal
		weights: [12]int
		for i in 0 ..< 5 {
			a := rand.int_max(4)
			b := (a + 1 + rand.int_max(3)) % 4
			left, right := x[a], x[b]
			if rand.int_max(2) == 1 {left = lit_not(left)}
			if rand.int_max(2) == 1 {right = lit_not(right)}
			p := new_bool_var(&m)
			if rand.int_max(2) == 1 {p = lit_not(p)}
			add_clause(&m, left, right, p)
			lits[2 * i], lits[2 * i + 1] = p, lit_not(p)
			weights[2 * i], weights[2 * i + 1] = rand.int_max(9) + 1, -rand.int_max(9)
			if trial % 2 == 1 {weights[2 * i] *= -1; weights[2 * i + 1] *= -1}
			add_hint(&m, p, true)
		}
		lits[10], lits[11] = x[0], x[3]
		weights[10], weights[11] = rand.int_max(15) - 7, rand.int_max(15) - 7
		g := Goal {
			lits    = lits[:],
			weights = weights[:],
		}
		lo, hi := max(int), min(int)
		for mask in 0 ..< 512 {
			v: [9]bool
			for &bit, j in v {bit = mask & (1 << uint(j)) != 0}
			if formula_satisfied(m.formula, v[:]) {
				cost := goal_cost(g, Snapshot{bools = v[:]})
				lo, hi = min(lo, cost), max(hi, cost)
			}
		}
		for maximize in ([]bool{false, true}) {
			s := Search {
				binary_search = .Auto,
			}
			solve := model_maximize if maximize else model_minimize
			status, value, bits := solve(&m, g, search = &s)
			defer delete(bits)
			if lo > hi {testing.expect_value(test, status, Result.Unsat); continue}
			if !testing.expect_value(test, status, Result.Sat) {continue}
			testing.expect(test, s.optimal && formula_satisfied(m.formula, bits))
			testing.expect_value(test, value, hi if maximize else lo)
			testing.expect_value(test, s.bound, value)
			testing.expect_value(test, goal_cost(g, Snapshot{bools = bits}), value)
		}
	}
}

@(test)
pb_flip_guards :: proc(test: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x, y, z := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
	add_clause(&m, x, y, z)
	add_clause(&m, lit_not(x), y)
	s: Search
	t := PB_Tree {
		search = &s,
		f      = m.formula,
	}
	// x and y are shared. The only private literal has the wrong polarity.
	row := Linear {
		lits    = {x, y, lit_not(z)},
		weights = {7, 4, 1},
		k       = 12,
	}
	none := pb_flips_make(&t, m.formula.clauses[:], &row)
	defer pb_flips_destroy(&none)
	testing.expect(test, none.price == nil)
	// A duplicate within a clause disables incremental scoring.
	add_clause(&m, y, y)
	row.lits[2] = z
	duplicate := pb_flips_make(&t, m.formula.clauses[:], &row)
	defer pb_flips_destroy(&duplicate)
	testing.expect(test, duplicate.price == nil)
}

@(test)
pb_flip_stop :: proc(test: ^testing.T) {
	cancel :: proc(data: rawptr, values: []int) {(^bool)(data)^ = true}
	m: Model
	defer model_destroy(&m)
	x, a, b := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
	add_clause(&m, x, a)
	add_clause(&m, lit_not(x), b)
	add_hint(&m, x, false)
	add_hint(&m, a, true)
	add_hint(&m, b, false)
	g := Goal {
		lits    = {a, b},
		weights = {7, 2},
	}
	stop := false
	s := Search {
		binary_search = .Auto,
		stop          = &stop,
		on_solution   = cancel,
		data          = &stop,
	}
	status, cost, bits := model_minimize(&m, g, search = &s)
	defer delete(bits)
	testing.expect_value(test, status, Result.Sat)
	testing.expect(test, stop && !s.optimal && s.bound <= 2 && formula_satisfied(m.formula, bits))
	testing.expect_value(test, s.solutions, 1)
	testing.expect_value(test, cost, 7)
}
