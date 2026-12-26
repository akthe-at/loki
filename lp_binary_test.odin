#+private
package loki

import "core:math/rand"
import "core:testing"
import "core:time"

@(test)
pb_root_bound :: proc(t: ^testing.T) {
	// 2x + 2y + s = 3, minimize -3x - 3y. Multiplying the row by
	// 3/2 gives -4.5 for the relaxation, hence an integer bound of -4.
	s := Search {
		bound = -6,
	}
	tree := PB_Tree {
		lp     = lp_make(1, 2, []int{0, 0}, []int{0, 1}, []f64{2, 2}),
		search = &s,
		sign   = 1,
	}
	defer lp_destroy(&tree.lp)
	tree.lp.hi[0], tree.lp.hi[1], tree.lp.hi[2] = 1, 1, 3
	tree.rhs[0] = 3
	tree.objective[0], tree.objective[1] = -3, -3
	testing.expect(t, !pb_cut(&tree, []f64{1.5}, 1, false, root = true))
	testing.expect_value(t, s.bound, -4)
	// An inferior dual suggestion cannot erase that bound.
	testing.expect(t, !pb_cut(&tree, []f64{-4}, 1, false, root = true))
	testing.expect_value(t, s.bound, -4)
	// The child x=y=0 has a much stronger bound, local to that child.
	tree.best, tree.cost = []bool{true, false}, -3
	tree.lp.hi[0], tree.lp.hi[1] = 0, 0
	testing.expect(t, pb_cut(&tree, []f64{0}, 1, false))
	testing.expect_value(t, s.bound, -4)
	// Positive fractional minima must round up as well.
	tree.best = nil
	tree.constant = 8
	tree.lp.hi[0], tree.lp.hi[1] = 1, 1
	testing.expect(t, !pb_cut(&tree, []f64{1.5}, 1, false, root = true))
	testing.expect_value(t, s.bound, 4)
}

@(test)
pb_interrupted_root_bound :: proc(t: ^testing.T) {
	stop_first :: proc(data: rawptr, _: []int) {(^bool)(data)^ = true}
	// The LP takes y and 1/4 of x. Rounding gives a first value of
	// five, while the exact upper bound of six still admits x alone.
	for profile in ([]Binary_Search{.Tree, .Auto}) {
		m: Model
		defer model_destroy(&m)
		x, y, z := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
		lits := []Literal{x, y, z}
		add_linear(&m, lits, []int{4, 3, 2}, .Le, 4)
		add_linear(&m, lits, nil, .Ge, 1)
		g := Goal {
			lits    = lits,
			weights = {6, 5, 2},
		}
		stop := false
		s := Search {
			binary_search = profile,
			stop          = &stop,
			data          = &stop,
			on_solution   = stop_first,
		}
		status, value, bits := model_maximize(&m, g, search = &s)
		defer delete(bits)
		testing.expect_value(t, status, Result.Sat)
		testing.expect_value(t, value, 5)
		testing.expect(t, stop && !s.optimal && s.proven_goals == 0)
		testing.expect_value(t, s.bound, 6)
		testing.expect_value(t, s.final_bound.?, 6)
		testing.expect(t, formula_satisfied(m.formula, bits))
	}
}

@(test)
pb_root_bound_admits_witnesses :: proc(t: ^testing.T) {
	// Any dual vector is safe, even stale prices after an iteration
	// limit. Include objective values that do not fit exactly in f64.
	for trial in 0 ..< 256 {
		s: Search
		tree := PB_Tree {
			search   = &s,
			sign     = -1 if trial % 2 == 0 else 1,
			constant = rand.int_max(101) - 50,
		}
		vars := 8
		witness: [8]bool
		value := tree.constant
		for &x, j in witness {
			x = rand.int_max(2) == 1
			tree.objective[j] = (rand.int_max(101) - 50) * (1 << 50)
			if x {value += tree.objective[j]}
		}
		s.bound = -tree.sign * (SUM_LIMIT / 4)
		rows, cols: [32]int
		coeff: [32]f64
		prices: [4]f64
		for &price, i in prices {
			price = f64(rand.int_max(2000000) - 1000000) / 7
			tree.rhs[i] = rand.int_max(100)
			for x, j in witness {
				a := rand.int_max(2000001) - 1000000
				k := i * vars + j
				rows[k], cols[k], coeff[k] = i, j, f64(a)
				if x {tree.rhs[i] += a}
			}
		}
		tree.lp = lp_make(len(prices), vars, rows[:], cols[:], coeff[:])
		defer lp_destroy(&tree.lp)
		for &hi, i in tree.lp.hi {hi = 1 if i < vars else 100}
		testing.expect(t, !pb_cut(&tree, prices[:], -1, false, root = true))
		testing.expect(t, tree.sign * s.bound <= value)
	}
}

@(test)
pb_signed_prices :: proc(t: ^testing.T) {
	// x + 2y + slack = 3. A branch confines slack to [1, 2].
	// The feasible pairs are (0, 1) and (1, 0). Minimize x - y.
	tree := PB_Tree {
		lp   = lp_make(1, 2, []int{0, 0}, []int{0, 1}, []f64{1, 2}),
		best = []bool{true, false},
		cost = 1,
	}
	defer lp_destroy(&tree.lp)
	tree.lp.hi[0], tree.lp.hi[1] = 1, 1
	tree.lp.lo[2], tree.lp.hi[2] = 1, 2
	tree.rhs[0] = 3
	tree.objective[0], tree.objective[1] = 1, -1
	// No multiplier may rule out the improving assignment, even a
	// stale, rounded or arbitrarily bad simplex suggestion.
	for v in ([8]f64{-1e7, -200, -1.333, -0.01, 0, 0.5, 1, 999999}) {
		testing.expect(t, !pb_cut(&tree, []f64{v}, 1, false))
		testing.expect(t, !pb_cut(&tree, []f64{v}, 1, true))
	}
	// Fix x=1. A positive price on the lower slack bound rules out
	// y=1 for the strict cutoff, while y=0 remains feasible.
	tree.lp.lo[0] = 1
	testing.expect(t, pb_cut(&tree, []f64{0.5}, 1, false))
	testing.expect(t, !pb_cut(&tree, []f64{1}, 1, true))
	// Fix x=y=0. A negative price uses the upper slack bound.
	tree.lp.lo[0], tree.lp.hi[0], tree.lp.hi[1] = 0, 0, 0
	testing.expect(t, pb_cut(&tree, []f64{-1}, 1, true))
}

@(test)
pb_cost_fixing :: proc(t: ^testing.T) {
	// From incumbent zero, 7x - 5y + 4z + 10w must reach -1.
	// Thus x=0, y=1, and z is still free (the cutoff includes -1).
	// w is deliberately left for branching.
	tree := PB_Tree {
		lp   = lp_make(0, 4, nil, nil, nil),
		best = []bool{false, false, false, false},
	}
	defer lp_destroy(&tree.lp)
	tree.objective[0], tree.objective[1] = 7, -5
	tree.objective[2], tree.objective[3] = 4, 10
	for &v in tree.lp.hi {v = 1}
	fix := PB_Fix {
		split = 3,
	}
	testing.expect(t, !pb_cut(&tree, nil, -1, false, &fix))
	testing.expect_value(t, fix.n, 2)
	testing.expect_value(t, tree.lp.hi[0], 0)
	testing.expect_value(t, tree.lp.lo[1], 1)
	for j in 2 ..< 4 {
		testing.expect_value(t, tree.lp.lo[j], 0)
		testing.expect_value(t, tree.lp.hi[j], 1)
	}
}

@(test)
pb_shape :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x, y, z := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
	add_clause(&m, x, y)
	// y OR !z encoded as !y + z <= 1.
	add_linear(&m, []Literal{lit_not(y), z}, nil, .Le, 1)
	direction: [128]int
	testing.expect_value(t, pb_method(m.formula, direction[:]), PB_Method.Boolean)
	testing.expect_value(t, direction[lit_var(y)], 1)
	testing.expect_value(t, direction[lit_var(z)], -1)
	goal := Goal {
		lits    = {x, y, z},
		weights = {3, 4, -2},
	}
	search := Search {
		time_limit = time.Second,
	}
	result, cost, solution := experimental_pb(&m, goal, &search, adaptive = true)
	defer delete(solution)
	testing.expect_value(t, result, Result.Sat)
	testing.expect_value(t, cost, 2)
	testing.expect(t, search.optimal && formula_satisfied(m.formula, solution))
	add_clause(&m, lit_not(x), z)
	direction = {}
	testing.expect_value(t, pb_method(m.formula, direction[:]), PB_Method.Clausal)
	add_linear(&m, []Literal{x, y, z}, []int{2, 3, 5}, .Le, 6)
	direction = {}
	testing.expect_value(t, pb_method(m.formula, direction[:]), PB_Method.Slack)
}

// Half the instances have one helpful direction per variable.
// The others include opposing rows and can be infeasible.
@(test)
pb_adaptive_enumeration :: proc(t: ^testing.T) {
	rand.reset(9051)
	for trial in 0 ..< 500 {
		m: Model
		defer model_destroy(&m)
		lits, terms: [8]Literal
		weights, coeff: [8]int
		for &l, j in lits {
			l = new_bool_var(&m)
			terms[j] = l if rand.int_max(2) == 0 else lit_not(l)
			weights[j] = rand.int_max(31) - 15
			if trial % 3 == 0 {add_hint(&m, l, j % 2 == 0)}
		}
		for i in 0 ..< 6 {
			for &a, j in coeff {
				a = rand.int_max(6)
				if trial % 2 == 1 && rand.int_max(3) == 0 {a = -a}
			}
			add_linear(&m, terms[:], coeff[:], .Le, rand.int_max(16))
		}
		goal := Goal {
			lits    = lits[:],
			weights = weights[:],
		}
		best := max(int)
		for mask in 0 ..< 256 {
			values: [8]bool
			for &bit, j in values {bit = mask & (1 << uint(j)) != 0}
			if formula_satisfied(m.formula, values[:]) {
				best = min(best, goal_cost(goal, Snapshot{bools = values[:]}))
			}
		}
		search := Search {
			time_limit = time.Second,
		}
		result, cost, solution := experimental_pb(&m, goal, &search, adaptive = true)
		defer delete(solution)
		if best == max(int) {
			testing.expect_value(t, result, Result.Unsat)
		} else if testing.expect_value(t, result, Result.Sat) {
			testing.expect(t, search.optimal && formula_satisfied(m.formula, solution))
			testing.expect_value(t, cost, best)
			testing.expect_value(t, search.bound, best)
			testing.expect_value(t, goal_cost(goal, Snapshot{bools = solution}), best)
		}
	}
}

@(test)
pb_expired_node :: proc(t: ^testing.T) {
	search := Search {
		time_limit = time.Millisecond,
	}
	tree := PB_Tree {
		search = &search,
		start  = time.tick_add(time.tick_now(), -time.Second),
	}
	testing.expect(t, !pb_visit(&tree, 0))
	testing.expect(t, !search.optimal)
}

// Include repeated objective terms, free variables and unattainable
// targets. Compare with full enumeration on the original formula.
@(test)
pb_sums_enumeration :: proc(t: ^testing.T) {
	rand.reset(47854)
	for trial in 0 ..< 250 {
		m: Model
		defer model_destroy(&m)
		x: [9]Literal
		for &l in x {l = new_bool_var(&m)}
		for i in 0 ..< 2 {
			row := x[i * 4:i * 4 + 4]
			w: [4]int
			for &a in w {a = (rand.int_max(15) - 7) * (i + 1)}
			k := rand.int_max(21) - 10
			if trial % 2 == 0 {
				add_linear(&m, row, w[:], .Eq, k)
			} else {
				add_linear(&m, row, w[:], .Ge, k - 4)
				add_linear(&m, row, w[:], .Le, k + 5)
			}
		}
		terms: [13]Literal
		costs: [13]int
		for &l, i in terms {
			l = x[i % len(x)]
			if rand.int_max(2) == 1 {l = lit_not(l)}
			costs[i] = rand.int_max(101) - 50
		}
		g := Goal {
			lits    = terms[:],
			weights = costs[:],
		}
		best := min(int)
		for mask in 0 ..< 512 {
			bits: [9]bool
			for &b, j in bits {b = mask & (1 << uint(j)) != 0}
			if formula_satisfied(m.formula, bits[:]) {
				best = max(best, goal_cost(g, Snapshot{bools = bits[:]}))
			}
		}
		s := Search {
			binary_search = .Auto,
		}
		status, cost, solution := model_maximize(&m, g, search = &s)
		defer delete(solution)
		if best == min(int) {
			testing.expect_value(t, status, Result.Unsat)
		} else if testing.expect_value(t, status, Result.Sat) {
			testing.expect(t, s.optimal && formula_satisfied(m.formula, solution))
			testing.expect_value(t, cost, best)
			testing.expect_value(t, s.bound, best)
			testing.expect_value(t, goal_cost(g, Snapshot{bools = solution}), best)
		}
	}
}

@(test)
pb_sum_limits :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x: [140]Literal
	for &l in x {l = new_bool_var(&m)}
	add_linear(&m, x[:], nil, .Eq, 70)
	g := Goal {
		lits = x[:],
	}
	s := Search {
		binary_search = .Auto,
	}
	status, value, bits := model_minimize(&m, g, search = &s)
	defer delete(bits)
	testing.expect_value(t, status, Result.Sat)
	testing.expect_value(t, value, 70)
	testing.expect(t, s.optimal && s.decisions == 0 && s.lp_work == 0 && s.deterministic_time > 0)
	sums: [dynamic]PB_Sum
	defer delete(sums)
	add_linear(&m, x[1:3], nil, .Le, 1)
	testing.expect(t, !pb_sums(m.formula.linears[:], len(x), &sums))
	clear(&sums)
	add_linear(&m, x[:2], []int{100000, 99999}, .Le, 80000)
	testing.expect(t, !pb_sums(m.formula.linears[3:], len(x), &sums))
}

@(test)
pb_conflict_cover :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x, y, z := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
	add_clause(&m, lit_not(x), y)
	add_linear(&m, []Literal{x, z}, nil, .Le, 1)
	add_linear(&m, []Literal{lit_not(y), z}, nil, .Le, 1)
	g := Goal {
		lits    = {x, lit_not(y), z},
		weights = {5, 6, 2},
	}
	s := Search {
		binary_search = .Auto,
	}
	status, cost, bits := model_maximize(&m, g, search = &s)
	defer delete(bits)
	testing.expect_value(t, status, Result.Sat)
	testing.expect(t, s.optimal && formula_satisfied(m.formula, bits))
	testing.expect_value(t, cost, 6)
	testing.expect_value(t, s.lp_stats.root_rows, 1)
	testing.expect_value(t, len(m.formula.linears), 2)
	testing.expect_value(t, len(m.formula.clauses), 1)
}

@(test)
pb_sums_cancel :: proc(t: ^testing.T) {
	cancel :: proc(data: rawptr, values: []int) {(^bool)(data)^ = true}
	m: Model
	defer model_destroy(&m)
	x, y := new_bool_var(&m), new_bool_var(&m)
	add_linear(&m, []Literal{x, y}, []int{2, 3}, .Le, 3)
	g := Goal {
		lits    = {x, y},
		weights = {7, 5},
	}
	stop := false
	s := Search {
		binary_search = .Auto,
		stop          = &stop,
		data          = &stop,
		on_solution   = cancel,
	}
	status, cost, bits := model_maximize(&m, g, search = &s)
	defer delete(bits)
	testing.expect_value(t, status, Result.Sat)
	testing.expect(t, stop && !s.optimal && s.proven_goals == 0)
	testing.expect_value(t, cost, 0)
	testing.expect_value(t, s.bound, 12)
	testing.expect(t, formula_satisfied(m.formula, bits))
}

@(test)
pb_clause_conversion :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a, b, c := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
	add_clause(&m, a, b, c)
	for i in 0 ..< 260 {add_linear(&m, []Literal{a, lit_not(b), lit_not(c)}, nil, .Le, 2)}
	g := Goal {
		lits    = {a, b, c},
		weights = {1, 2, 3},
	}
	for presolve in ([]bool{false, true}) {
		s := Search {
			binary_search = .Auto,
			presolve      = presolve,
		}
		status, cost, bits := model_minimize(&m, g, search = &s)
		defer delete(bits)
		testing.expect_value(t, status, Result.Sat)
		testing.expect(t, s.optimal && s.lp_work == 0 && formula_satisfied(m.formula, bits))
		testing.expect_value(t, cost, 2)
		testing.expect_value(t, len(m.formula.clauses), 1)
		testing.expect_value(t, len(m.formula.linears), 260)
	}
}

// The private cutoff must survive backtracking and leave the source
// formula reusable in either objective direction, even after a proof.
@(test)
pb_cdcl_enumeration :: proc(t: ^testing.T) {
	rand.reset(904471)
	for trial in 0 ..< 300 {
		m: Model
		defer model_destroy(&m)
		x: [8]Literal
		for &l in x {
			l = new_bool_var(&m)
			if trial % 3 == 0 {add_hint(&m, l, rand.int_max(2) == 1)}
		}
		add_clause(&m, x[0], x[1])
		add_clause(&m, lit_not(x[0]), x[2])
		for i in 0 ..< trial % 42 {
			a, b, c := rand.int_max(8), rand.int_max(7), rand.int_max(6)
			if b >= a {b += 1}
			if c >= min(a, b) {c += 1}
			if c >= max(a, b) {c += 1}
			clause := [3]Literal{x[a], x[b], x[c]}
			for &l in clause {if rand.int_max(2) == 1 {l = lit_not(l)}}
			if i % 2 ==
			   0 {add_clause(&m, ..clause[:])} else {add_linear(&m, clause[:], nil, .Ge, 1)}
		}
		terms: [15]Literal
		w: [15]int
		for &l, i in terms {
			l = x[rand.int_max(8)]
			if rand.int_max(2) == 1 {l = lit_not(l)}
			w[i] = rand.int_max(101) - 50
		}
		g := Goal {
			lits    = terms[:],
			weights = w[:],
		}
		if trial % 10 == 0 {g = Goal {
				lits = {x[0], lit_not(x[0])},
			}}
		lo, hi := max(int), min(int)
		for mask in 0 ..< 256 {
			v: [8]bool
			for &b, j in v {b = mask & (1 << uint(j)) != 0}
			if !formula_satisfied(m.formula, v[:]) {continue}
			val := goal_cost(g, Snapshot{bools = v[:]})
			lo, hi = min(lo, val), max(hi, val)
		}
		for maximize in ([]bool{false, true}) {
			s := Search {
				binary_search = .Auto,
				presolve      = trial % 4 == 0,
			}
			solve := model_maximize if maximize else model_minimize
			status, value, bits := solve(&m, g, search = &s)
			defer delete(bits)
			testing.expect_value(t, len(m.ints), 0)
			if lo > hi {testing.expect_value(t, status, Result.Unsat); continue}
			if !testing.expect_value(t, status, Result.Sat) {continue}
			testing.expect(t, s.optimal && formula_satisfied(m.formula, bits))
			testing.expect_value(t, value, hi if maximize else lo)
			testing.expect_value(t, goal_cost(g, Snapshot{bools = bits}), value)
			testing.expect_value(t, s.bound, value)
			testing.expect_value(t, s.proven_goals, 1)
		}
	}
}

@(test)
pb_cdcl_interrupted_cutoff :: proc(t: ^testing.T) {
	stop_first :: proc(data: rawptr, values: []int) {(^bool)(data)^ = true}
	m: Model
	defer model_destroy(&m)
	x: [160]Literal
	for &l in x {l = new_bool_var(&m)}
	add_clause(&m, x[0], x[1])
	add_clause(&m, lit_not(x[0]), x[1])
	add_clause(&m, x[2])
	for l in x {add_hint(&m, l, false)}
	g := Goal {
		lits = x[:],
	}
	stop := false
	s := Search {
		binary_search = .Auto,
		stop          = &stop,
		data          = &stop,
		on_solution   = stop_first,
	}
	status, cost, bits := model_maximize(&m, g, search = &s)
	defer delete(bits)
	testing.expect_value(t, status, Result.Sat)
	testing.expect(t, stop && !s.optimal && s.proven_goals == 0)
	testing.expect(t, formula_satisfied(m.formula, bits))
	testing.expect_value(t, goal_cost(g, Snapshot{bools = bits}), cost)
	testing.expect_value(t, s.first_objective, cost)
	testing.expect(t, cost < len(x) && s.bound >= len(x))
	testing.expect_value(t, len(m.formula.linears), 0)
	testing.expect_value(t, len(m.ints), 0)
	// A new solve must not inherit the previous cutoff or its learned units.
	s = Search {
		binary_search = .Auto,
	}
	result, value, witness := model_minimize(&m, g, search = &s)
	defer delete(witness)
	testing.expect_value(t, result, Result.Sat)
	testing.expect(t, s.optimal && formula_satisfied(m.formula, witness))
	testing.expect_value(t, value, 2)
}
