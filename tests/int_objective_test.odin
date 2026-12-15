package tests

import loki ".."
import "base:runtime"
import "core:math/rand"
import "core:slice"
import "core:testing"
import "core:time"

// Obj_Model is a small random model with a random goal, kept as plain numbers
// so the test can find the optimum without loki.
@(private = "file")
Obj_Model :: struct {
	domains: [3][]int,
	n_ints:  int,
	n_bools: int,
	cons:    [dynamic]Obj_Con,
	goals:   [2]Obj_Goal,
}

@(private = "file")
Obj_Con :: struct {
	vars:  [3]int,
	coefs: [3]int,
	n:     int,
	op:    loki.Linear_Op,
	k:     int,
}

// Obj_Goal: coefs on the integer variables, weights on the Booleans.
@(private = "file")
Obj_Goal :: struct {
	coefs:   [3]int,
	weights: [2]int,
}

@(private = "file")
random_obj_model :: proc() -> (r: Obj_Model) {
	r.n_ints = 1 + rand.int_max(3)
	r.n_bools = rand.int_max(3)
	for i in 0 ..< r.n_ints {
		vals: [dynamic]int
		for v in -3 ..= 5 {
			if rand.int_max(2) == 0 {
				append(&vals, v)
			}
		}
		if len(vals) == 0 {
			append(&vals, rand.int_max(9) - 3)
		}
		r.domains[i] = vals[:]
	}
	for _ in 0 ..< rand.int_max(3) {
		c := Obj_Con {
			n  = 1 + rand.int_max(3),
			op = loki.Linear_Op(rand.int_max(3)),
			k  = rand.int_max(13) - 6,
		}
		for j in 0 ..< c.n {
			c.vars[j] = rand.int_max(r.n_ints)
			c.coefs[j] = rand.int_max(5) - 2
		}
		append(&r.cons, c)
	}
	for &g in r.goals {
		for i in 0 ..< r.n_ints {
			g.coefs[i] = rand.int_max(9) - 4
		}
		for i in 0 ..< r.n_bools {
			g.weights[i] = rand.int_max(9) - 4
		}
	}
	return r
}

@(private = "file")
obj_model_destroy :: proc(r: ^Obj_Model) {
	for i in 0 ..< r.n_ints {
		delete(r.domains[i])
	}
	delete(r.cons)
}

@(private = "file")
obj_con_holds :: proc(c: Obj_Con, values: []int) -> bool {
	sum := 0
	for j in 0 ..< c.n {
		sum += c.coefs[j] * values[c.vars[j]]
	}
	switch c.op {
	case .Le:
		return sum <= c.k
	case .Ge:
		return sum >= c.k
	case .Eq:
		return sum == c.k
	}
	return false
}

@(private = "file")
obj_cost :: proc(g: Obj_Goal, values: []int, bools: []bool) -> int {
	cost := 0
	for v, i in values {
		cost += g.coefs[i] * v
	}
	for b, i in bools {
		if b {
			cost += g.weights[i]
		}
	}
	return cost
}

// Obj_Built is r made in a loki model: its variables, and its goals as Goals.
// The Goal slices point into the struct, so it must not be copied after build.
@(private = "file")
Obj_Built :: struct {
	xs:      [3]loki.Int_Var,
	bs:      [2]loki.Literal,
	coefs:   [2][3]int,
	weights: [2][2]int,
}

@(private = "file")
build_obj :: proc(m: ^loki.Model, r: Obj_Model, b: ^Obj_Built) {
	for i in 0 ..< r.n_ints {
		b.xs[i] = loki.new_int_var_from_values(m, r.domains[i])
	}
	for i in 0 ..< r.n_bools {
		b.bs[i] = loki.new_bool_var(m)
	}
	for &c in r.cons {
		vars: [3]loki.Int_Var
		for j in 0 ..< c.n {
			vars[j] = b.xs[c.vars[j]]
		}
		loki.add_int_linear(m, vars[:c.n], c.coefs[:c.n], c.op, c.k)
	}
	for g, k in r.goals {
		b.coefs[k] = g.coefs
		b.weights[k] = g.weights
	}
}

@(private = "file")
goal_of :: proc(r: Obj_Model, b: ^Obj_Built, k: int) -> loki.Goal {
	return loki.Goal {
		lits = b.bs[:r.n_bools],
		weights = b.weights[k][:r.n_bools],
		vars = b.xs[:r.n_ints],
		coefs = b.coefs[k][:r.n_ints],
	}
}

// Brute force: every assignment of the integers and Booleans, in lex order of
// the two goals (goals[1] only breaks ties of goals[0]). best_max is the
// largest cost of goals[0]. feasible is false when nothing satisfies r.
@(private = "file")
obj_brute_force :: proc(
	r: Obj_Model,
) -> (
	feasible: bool,
	best_min: int,
	lex: [2]int,
	best_max: int,
) {
	idx: [3]int
	values: [3]int
	bools: [2]bool
	for {
		for i in 0 ..< r.n_ints {
			values[i] = r.domains[i][idx[i]]
		}
		ok := true
		for c in r.cons {
			ok &&= obj_con_holds(c, values[:r.n_ints])
		}
		if ok {
			for mask in 0 ..< 1 << uint(r.n_bools) {
				for i in 0 ..< r.n_bools {
					bools[i] = mask & (1 << uint(i)) != 0
				}
				c0 := obj_cost(r.goals[0], values[:r.n_ints], bools[:r.n_bools])
				c1 := obj_cost(r.goals[1], values[:r.n_ints], bools[:r.n_bools])
				if !feasible || c0 < lex[0] || (c0 == lex[0] && c1 < lex[1]) {
					lex = {c0, c1}
				}
				if !feasible || c0 > best_max {
					best_max = c0
				}
				feasible = true
			}
		}
		i := 0
		for i < r.n_ints {
			idx[i] += 1
			if idx[i] < len(r.domains[i]) {
				break
			}
			idx[i] = 0
			i += 1
		}
		if i == r.n_ints {
			break
		}
	}
	return feasible, lex[0], lex, best_max
}

// solution_costs reads both goals' costs from a solution with plain arithmetic.
@(private = "file")
solution_costs :: proc(
	m: ^loki.Model,
	r: Obj_Model,
	b: ^Obj_Built,
	solution: []bool,
) -> (
	costs: [2]int,
	ok: bool,
) {
	values: [3]int
	bools: [2]bool
	for i in 0 ..< r.n_ints {
		values[i] = loki.int_value(m, b.xs[i], solution)
	}
	for i in 0 ..< r.n_bools {
		bools[i] = loki.lit_is_true(b.bs[i], solution)
	}
	ok = true
	for c in r.cons {
		ok &&= obj_con_holds(c, values[:r.n_ints])
	}
	for g, k in r.goals {
		costs[k] = obj_cost(g, values[:r.n_ints], bools[:r.n_bools])
	}
	return costs, ok
}

// model_minimize, model_maximize and model_minimize_lex on 500 random models
// with integer and Boolean terms, negative coefficients and holes, against
// brute force. Each solution must satisfy the model and cost what loki says,
// and be reported optimal. LNS is on, and must have run along the way: its
// tries hold integers and Booleans at their best values, and a wrong hold or
// a wrong "optimal" from a try would show up here as a wrong cost.
@(test)
int_objective_brute_force :: proc(t: ^testing.T) {
	rand.reset(33)
	lns_tries := 0
	defer testing.expectf(t, lns_tries > 100, "LNS only ran %d tries", lns_tries)
	for round in 0 ..< 500 {
		r := random_obj_model()
		defer obj_model_destroy(&r)
		feasible, want_min, want_lex, want_max := obj_brute_force(r)
		want := loki.Result.Sat if feasible else loki.Result.Unsat

		{
			m: loki.Model
			defer loki.model_destroy(&m)
			b: Obj_Built
			build_obj(&m, r, &b)
			search: loki.Search
			result, cost, solution := loki.model_minimize(
				&m,
				goal_of(r, &b, 0),
				context.allocator,
				&search,
			)
			defer delete(solution)
			if !testing.expectf(
				t,
				result == want,
				"round %d minimize: %v, want %v",
				round,
				result,
				want,
			) {
				return
			}
			lns_tries += search.lns_tries
			testing.expectf(
				t,
				result != .Sat || search.optimal,
				"round %d minimize: not optimal",
				round,
			)
			if result == .Sat {
				got, ok := solution_costs(&m, r, &b, solution)
				testing.expectf(t, ok, "round %d minimize: solution breaks the model", round)
				testing.expectf(
					t,
					cost == want_min && got[0] == cost,
					"round %d minimize: cost %d (solution %d), want %d",
					round,
					cost,
					got[0],
					want_min,
				)
			}
		}
		{
			m: loki.Model
			defer loki.model_destroy(&m)
			b: Obj_Built
			build_obj(&m, r, &b)
			search: loki.Search
			result, value, solution := loki.model_maximize(
				&m,
				goal_of(r, &b, 0),
				context.allocator,
				&search,
			)
			defer delete(solution)
			testing.expectf(
				t,
				result == want,
				"round %d maximize: %v, want %v",
				round,
				result,
				want,
			)
			lns_tries += search.lns_tries
			if result == .Sat {
				got, ok := solution_costs(&m, r, &b, solution)
				testing.expectf(t, ok, "round %d maximize: solution breaks the model", round)
				testing.expectf(
					t,
					value == want_max && got[0] == value,
					"round %d maximize: value %d (solution %d), want %d",
					round,
					value,
					got[0],
					want_max,
				)
			}
		}
		{
			m: loki.Model
			defer loki.model_destroy(&m)
			b: Obj_Built
			build_obj(&m, r, &b)
			goals := [2]loki.Goal{goal_of(r, &b, 0), goal_of(r, &b, 1)}
			search: loki.Search
			result, costs, solution := loki.model_minimize_lex(
				&m,
				goals[:],
				context.allocator,
				&search,
			)
			defer delete(costs)
			defer delete(solution)
			testing.expectf(t, result == want, "round %d lex: %v, want %v", round, result, want)
			lns_tries += search.lns_tries
			if result == .Sat {
				got, ok := solution_costs(&m, r, &b, solution)
				testing.expectf(t, ok, "round %d lex: solution breaks the model", round)
				testing.expectf(
					t,
					costs[0] == want_lex[0] && costs[1] == want_lex[1],
					"round %d lex: costs %v, want %v",
					round,
					costs,
					want_lex,
				)
				testing.expectf(
					t,
					got[0] == costs[0] && got[1] == costs[1],
					"round %d lex: solution costs %v, reported %v",
					round,
					got,
					costs,
				)
			}
		}
	}
}

// The objective adds one constraint and one integer variable, and no
// Boolean variables of its own: 20 literals of weight 1,000 span 20,000,
// which once took 15 bits (and before that, 20,000 copies). The solution
// shows the objective's variable like any other, with the two bound literals
// around its value.
@(test)
objective_adds_no_boolean_variables :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	lits: [20]loki.Literal
	weights: [20]int
	for &l, i in lits {
		l = loki.new_bool_var(&m)
		weights[i] = 1000
	}
	loki.add_linear(&m, lits[:], nil, .Le, 7)

	result, value, solution := loki.model_maximize(&m, {lits = lits[:], weights = weights[:]})
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, value, 7000)
	testing.expect_value(t, m.formula.num_vars, 20 + 2)
	testing.expect_value(t, len(m.formula.linears), 1)
	testing.expect_value(t, len(m.formula.int_linears), 1)
	testing.expect_value(t, len(m.formula.int_domains), 1)
	testing.expect_value(t, len(m.formula.clauses), 0)
}

// A goal whose cost can't change: no rounds, no new Boolean variables, the right cost.
@(test)
fixed_goals_need_no_rounds :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 5, 5)
	n := m.formula.num_vars

	result, costs, solution := loki.model_minimize_lex(&m, {{vars = {x}, coefs = {3}}, {}})
	defer delete(costs)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, slice.equal(costs, []int{15, 0}))
	testing.expect_value(t, m.formula.num_vars, n)
}

// The bound belongs to the objective, not to a rule left open around it.
@(test)
objective_bound_ignores_rules :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 9)
	loki.begin_rule(&m, "x at least 4")
	loki.add_int_linear(&m, {x}, nil, .Ge, 4)

	result, cost, solution := loki.model_minimize(&m, {vars = {x}})
	defer delete(solution)
	loki.end_rule(&m)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, cost, 4)
	bound := m.formula.int_linears[len(m.formula.int_linears) - 1]
	testing.expectf(t, len(bound.enforcement) == 0, "bound enforced by %v", bound.enforcement)
}

@(test)
objective_of_an_unsat_model :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 3)
	loki.add_int_linear(&m, {x}, nil, .Ge, 4)
	result, cost, solution := loki.model_minimize(&m, {vars = {x}})
	testing.expect_value(t, result, loki.Result.Unsat)
	testing.expect_value(t, cost, 0)
	testing.expect(t, solution == nil)
}

GOAL_PANIC :: "loki: objective weights too large: see SUM_LIMIT"

// The panic skips model_destroy, so the model is built with the untracked heap
// allocator; the objective procs run under the tracking allocator, so if they
// allocated before panicking, the test would report a leak.
@(private = "file")
expect_goal_panic :: proc(t: ^testing.T) -> (m: ^loki.Model, x: loki.Int_Var) {
	tracking := context.allocator
	context.allocator = runtime.heap_allocator()
	m = new(loki.Model)
	x = loki.new_int_var(m, 0, 1)
	context.allocator = tracking
	testing.expect_assert_message(t, GOAL_PANIC)
	return m, x
}

// Costs may span SUM_LIMIT / 4 at most: the bound constraint needs the rest.
@(test)
minimize_refuses_a_span_past_a_quarter :: proc(t: ^testing.T) {
	m, x := expect_goal_panic(t)
	loki.model_minimize(m, {vars = {x}, coefs = {loki.SUM_LIMIT / 4 + 1}})
}

@(test)
maximize_refuses_a_span_past_a_quarter :: proc(t: ^testing.T) {
	m, x := expect_goal_panic(t)
	loki.model_maximize(m, {vars = {x}, coefs = {-(loki.SUM_LIMIT / 4 + 1)}})
}

@(test)
lex_refuses_a_constant_past_the_limit :: proc(t: ^testing.T) {
	m, _ := expect_goal_panic(t)
	tracking := context.allocator
	context.allocator = runtime.heap_allocator()
	z := loki.new_int_var(m, loki.SUM_LIMIT - 1, loki.SUM_LIMIT)
	context.allocator = tracking
	loki.model_minimize_lex(m, {{vars = {z, z}}})
}

// Exactly a quarter is fine: the bound constraint then fits SUM_LIMIT.
@(test)
objective_accepts_a_span_of_a_quarter :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 1)
	result, value, solution := loki.model_maximize(&m, {vars = {x}, coefs = {loki.SUM_LIMIT / 4}})
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, value, loki.SUM_LIMIT / 4)
}

// Two small models where a sum the LP derived once dropped a variable it
// still had (a variable whose terms cancelled and came back was divided
// twice by the gcd): the LP then reported the first infeasible and stopped
// the second short of its optimum. With the LP on and off, each must reach
// the optimum brute force finds. Four variables in 0..5, rows "sum <= k".
@(test)
int_objective_lp_matches_brute_force :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 20 * time.Second) // if a search ran away
	Case :: struct {
		rows:      [][4]int,
		k:         []int,
		objective: [4]int,
	}
	cases := []Case {
		{
			rows = {{-2, 3, -3, -2}, {-1, -2, 2, 2}, {3, -2, 0, 3}},
			k = {-4, -4, 3},
			objective = {1, -1, 0, -2},
		},
		{
			rows = {
				{-1, -3, -2, 2},
				{2, 3, -1, -2},
				{-3, 1, -2, -1},
				{2, 1, -2, -3},
				{-3, -3, -2, -2},
			},
			k = {-5, -3, -2, 0, -2},
			objective = {-2, 0, 2, -1},
		},
	}
	for c, ci in cases {
		// brute force
		best, found := 0, false
		for a in 0 ..< 6 * 6 * 6 * 6 {
			x := [4]int{a % 6, a / 6 % 6, a / 36 % 6, a / 216}
			ok := true
			for row, i in c.rows {
				sum := 0
				for j in 0 ..< 4 {
					sum += row[j] * x[j]
				}
				ok &&= sum <= c.k[i]
			}
			if !ok {
				continue
			}
			cost := 0
			for j in 0 ..< 4 {
				cost += c.objective[j] * x[j]
			}
			if !found || cost < best {
				best, found = cost, true
			}
		}
		testing.expectf(t, found, "case %d: brute force found no solution", ci)

		for level in 0 ..= 1 {
			m: loki.Model
			defer loki.model_destroy(&m)
			v: [4]loki.Int_Var
			for &x in v {
				x = loki.new_int_var(&m, 0, 5)
			}
			for &row, i in c.rows {
				loki.add_int_linear(&m, v[:], row[:], .Le, c.k[i])
			}
			objective := c.objective
			search := loki.Search {
				linearization_level = level,
				max_conflicts       = 100_000, // backstop
			}
			result, cost, solution := loki.model_minimize(
				&m,
				{vars = v[:], coefs = objective[:]},
				context.allocator,
				&search,
			)
			defer delete(solution)
			testing.expectf(
				t,
				result == .Sat && search.optimal && cost == best,
				"case %d, LP level %d: %v, cost %d, optimal %v; brute force: %d",
				ci,
				level,
				result,
				cost,
				search.optimal,
				best,
			)
		}
	}
}

// The same against brute force, on 1,000 random models with enough rows over
// the same few variables for the LP's sums to cancel terms and bring them
// back (the models above came from this): three or four variables in 0..5,
// three to five rows, a random goal, the LP on.
@(test)
int_objective_lp_random_matches_brute_force :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second) // well under 1 s
	rand.reset(1)
	for round in 0 ..< 1000 {
		n := 3 + rand.int_max(2)
		rows := make([][4]int, 3 + rand.int_max(3))
		defer delete(rows)
		k := make([]int, len(rows))
		defer delete(k)
		for &row, i in rows {
			for j in 0 ..< n {
				row[j] = rand.int_max(7) - 3
			}
			k[i] = rand.int_max(11) - 5
		}
		objective: [4]int
		for j in 0 ..< n {
			objective[j] = rand.int_max(5) - 2
		}

		best, found := 0, false
		size := 1
		for _ in 0 ..< n {
			size *= 6
		}
		for a in 0 ..< size {
			x: [4]int
			rest := a
			for j in 0 ..< n {
				x[j] = rest % 6
				rest /= 6
			}
			ok := true
			for row, i in rows {
				sum := 0
				for j in 0 ..< n {
					sum += row[j] * x[j]
				}
				ok &&= sum <= k[i]
			}
			cost := 0
			for j in 0 ..< n {
				cost += objective[j] * x[j]
			}
			if ok && (!found || cost < best) {
				best, found = cost, true
			}
		}

		for level in 1 ..= 2 {
			m: loki.Model
			defer loki.model_destroy(&m)
			v: [4]loki.Int_Var
			for j in 0 ..< n {
				v[j] = loki.new_int_var(&m, 0, 5)
			}
			for &row, i in rows {
				loki.add_int_linear(&m, v[:n], row[:n], .Le, k[i])
			}
			search := loki.Search {
				linearization_level = level,
				no_lns              = true,
				max_conflicts       = 100_000, // backstop
			}
			result, cost, solution := loki.model_minimize(
				&m,
				{vars = v[:n], coefs = objective[:n]},
				context.allocator,
				&search,
			)
			defer delete(solution)
			ok := result == .Sat && search.optimal && cost == best if found else result == .Unsat
			if !testing.expectf(
				t,
				ok,
				"round %d, LP level %d: %v, cost %d, optimal %v; brute force: found %v, best %d",
				round,
				level,
				result,
				cost,
				search.optimal,
				found,
				best,
			) {
				return
			}
		}
	}
}

@(test)
initial_enumerated :: proc(t: ^testing.T) {
	rand.reset(819)
	for i in 0 ..< 64 {
		r := random_obj_model()
		defer obj_model_destroy(&r)
		feasible, _, lex, _ := obj_brute_force(r)
		for mode in loki.Initial_Search {
			m: loki.Model
			defer loki.model_destroy(&m)
			b: Obj_Built
			build_obj(&m, r, &b)
			s := loki.Search {
				initial_search = mode,
				presolve       = i % 2 == 0,
				no_lns         = i % 3 == 0,
			}
			goals := [2]loki.Goal{goal_of(r, &b, 0), goal_of(r, &b, 1)}
			status, costs, bits := loki.model_minimize_lex(&m, goals[:], search = &s)
			defer delete(costs)
			defer delete(bits)
			if !feasible {
				testing.expect_value(t, status, loki.Result.Unsat)
				continue
			}
			if !testing.expect_value(t, status, loki.Result.Sat) {return}
			actual, ok := solution_costs(&m, r, &b, bits)
			testing.expect(t, ok && actual == lex && s.optimal && s.proven_goals == 2)
			testing.expect(t, costs[0] == lex[0] && costs[1] == lex[1] && s.bound == lex[0])
		}
	}
}

@(test)
lns_tuning_enumerated :: proc(t: ^testing.T) {
	rand.reset(785)
	for i in 0 ..< 96 {
		r := random_obj_model()
		defer obj_model_destroy(&r)
		feasible, _, lex, _ := obj_brute_force(r)
		m: loki.Model
		defer loki.model_destroy(&m)
		b: Obj_Built
		build_obj(&m, r, &b)
		s := loki.Search {
			presolve = i % 2 == 0,
			lns_final_only = true,
			lns_keep_size = true,
			lns_repeat = true,
			lns_tuning = {
				start_fraction = 0.1,
				short = true,
				alternatives = i % 3 != 0,
				free_integers = true,
				relaxation = i % 4 < 2,
				halve = i % 5 == 0,
			},
		}
		goals := [2]loki.Goal{goal_of(r, &b, 0), goal_of(r, &b, 1)}
		status, costs, bits := loki.model_minimize_lex(&m, goals[:], search = &s)
		defer delete(bits)
		defer delete(costs)
		if !feasible {
			testing.expect_value(t, status, loki.Result.Unsat)
			continue
		}
		if !testing.expect_value(t, status, loki.Result.Sat) {return}
		actual, ok := solution_costs(&m, r, &b, bits)
		testing.expect(t, ok && actual == lex && s.optimal && s.proven_goals == 2)
		testing.expect(t, costs[0] == lex[0] && costs[1] == lex[1] && s.bound == lex[0])
	}
}
