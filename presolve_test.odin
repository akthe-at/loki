#+private
package loki

import "core:testing"

@(test)
presolve_exhaustive :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	failed := new_bool_var(&m)
	fork := new_bool_var(&m)
	common := new_bool_var(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	c := new_bool_var(&m)
	d := new_bool_var(&m)
	e := new_bool_var(&m)
	j := new_bool_var(&m)
	k := new_bool_var(&m)
	n :: lit_not
	add_clause(&m, n(failed), fork)
	add_clause(&m, n(failed), n(fork))
	add_clause(&m, fork, common)
	add_clause(&m, n(fork), common)
	add_at_most_one(&m, {a, b, c})
	add_linear(&m, {a, b, c, common}, {2, 3, 4, 2}, .Le, 6)
	add_linear(&m, {a, n(failed), e}, {2, 3, 1}, .Le, 4, {common, d})
	add_linear(&m, {a, b}, nil, .Le, -1, {failed, d})
	add_clause(&m, n(fork), j)
	add_clause(&m, n(fork), k)
	add_clause(&m, n(j), n(k), d)
	add_clause(&m, k, k, d)
	add_clause(&m, a, n(a))

	reduced, report := formula_presolve(&m.formula)
	defer formula_destroy(&reduced)
	testing.expect_value(t, report.fixed, 2)
	testing.expect(t, report.cliques > 0)
	testing.expect(t, report.implications > 0)
	testing.expect(t, report.work > 0 && report.wall > 0)
	testing.expect_value(t, report.after, formula_size(&reduced))
	s := solver_make(&reduced)
	defer solver_destroy(&s)
	s.linearization_level = 0
	for mask in 0 ..< (1 << 10) {
		values: [10]bool
		assumptions: [10]Literal
		for &v, i in values {
			v = mask & (1 << uint(i)) != 0
			l := lit_pos(Var(i))
			assumptions[i] = l if v else n(l)
		}
		expected := formula_satisfied(m.formula, values[:])
		if !testing.expect_value(t, formula_satisfied(reduced, values[:]), expected) {
			return
		}
		if !testing.expect_value(t, solve_with_assumptions(&s, assumptions[:]) == .Sat, expected) {
			return
		}
	}
}

@(test)
presolve_finds_cliques_across_binary_linear_rows :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	c := new_bool_var(&m)
	d := new_bool_var(&m)
	guard := new_bool_var(&m)
	add_linear(&m, {a, b}, {-1, -1}, .Ge, -1)
	add_linear(&m, {a, c}, {4, 2}, .Le, 4)
	add_linear(&m, {b, c}, nil, .Le, 1)
	add_linear(&m, {a, d}, nil, .Le, 1, {guard})
	add_linear(&m, {a, d, guard}, nil, .Le, 2)

	reduced, report := formula_presolve(&m.formula)
	defer formula_destroy(&reduced)
	testing.expect_value(t, report.cliques, 1)
	for mask in 0 ..< (1 << 5) {
		values: [5]bool
		for &value, i in values {
			value = mask & (1 << uint(i)) != 0
		}
		testing.expect_value(t, formula_satisfied(reduced, values[:]),
		                     formula_satisfied(m.formula, values[:]))
	}
}

@(test)
presolve_objective_coordinates :: proc(t: ^testing.T) {
	for maximize in ([2]bool{false, true}) {
		m: Model
		defer model_destroy(&m)
		fixed := new_bool_var(&m)
		free := new_bool_var(&m)
		x := new_int_var_from_values(&m, {-2, 1, 4})
		at_least_one := int_ge(&m, x, 1)
		add_clause(&m, fixed)
		rule := begin_rule(&m, "minimum")
		add_clause(&m, at_least_one)
		end_rule(&m)
		add_hint(&m, fixed, false)
		add_hint(&m, free, maximize)
		add_hint(&m, x, 4)
		goal := Goal {
			lits    = {fixed, lit_not(fixed), free},
			weights = {-7, 99, 3},
			vars    = {x},
			coefs   = {2},
		}
		Costs :: struct {
			first, last: int,
			seen:        bool,
		}
		costs: Costs
		record :: proc(data: rawptr, costs: []int) {
			c := (^Costs)(data)
			if !c.seen {
				c.first = costs[0]
				c.seen = true
			}
			c.last = costs[0]
		}
		search := Search {
			presolve    = true,
			lp_root     = .Full,
			on_solution = record,
			data        = &costs,
		}
		r: Result
		cost: int
		solution: []bool
		if maximize {
			r, cost, solution = model_maximize(&m, goal, search = &search)
		} else {
			r, cost, solution = model_minimize(&m, goal, search = &search)
		}
		defer delete(solution)
		if !testing.expect_value(t, r, Result.Sat) {
			return
		}
		want := 4 if maximize else -5
		testing.expect_value(t, cost, want)
		testing.expect_value(t, costs.last, want)
		testing.expect_value(t, costs.first, 4 if maximize else 1)
		testing.expect_value(t, search.bound, want)
		testing.expect(t, search.optimal && formula_satisfied(m.formula, solution))
		testing.expect(t, lit_is_true(rule, solution) && lit_is_true(fixed, solution))
		testing.expect_value(t, int_value(&m, x, solution), 4 if maximize else 1)
	}
}

@(test)
presolve_infeasible_and_stopped :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_bool_var(&m)
	y := new_bool_var(&m)
	for a in ([2]Literal{x, lit_not(x)}) {
		add_clause(&m, a, y)
		add_clause(&m, a, lit_not(y))
	}
	search := Search {
		presolve = true,
	}
	r, _, solution := model_minimize(&m, Goal{lits = {x}}, search = &search)
	defer delete(solution)
	testing.expect_value(t, r, Result.Unsat)

	stop := true
	reduced, report := formula_presolve(&m.formula, stop = &stop)
	defer formula_destroy(&reduced)
	testing.expect_value(t, report.probes, 0)
	for mask in 0 ..< 4 {
		values := [2]bool{mask & 1 != 0, mask & 2 != 0}
		testing.expect_value(t, formula_satisfied(reduced, values[:]), false)
	}
}

@(test)
presolve_root_lp_bound :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_bool_var(&m)
	y := new_bool_var(&m)
	z := new_bool_var(&m)
	fixed := new_bool_var(&m)
	add_clause(&m, fixed)
	add_at_most_one(&m, {x, y, z})
	goal := Goal {
		lits    = {x, y, z, fixed},
		weights = {-1, -1, -1, 7},
	}
	gb := goal_bound_make(&m, goal)
	reduced, report := formula_presolve(&m.formula)
	defer formula_destroy(&reduced)
	testing.expect_value(t, report.cliques, 1)
	testing.expect_value(t, len(reduced.int_linears[0].lits), 3)
	s := solver_make(&reduced)
	defer solver_destroy(&s)
	s.lp_root = .Full
	s.lp_objective = i32(gb.slack)
	testing.expect_value(t, solve(&s), Result.Sat)
	testing.expect(t, s.lp_calls > 0)
	// The reduced row has three terms but the root bound still includes +7.
	testing.expect_value(t, gb.low + s.int_lb[gb.slack], 6)
}

@(test)
presolve_weighted_amo :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	c := new_bool_var(&m)
	d := new_bool_var(&m)
	add_linear(&m, {a, b, c}, {2, 2, 3}, .Le, 4)
	add_linear(&m, {b, c, d}, {3, 3, 4}, .Le, 4)
	reduced, _ := formula_presolve(&m.formula)
	defer formula_destroy(&reduced)
	testing.expect_value(t, reduced.linears[0].k, 4)
	testing.expect_value(t, reduced.linears[1].k, 1)
	for mask in 0 ..< 16 {
		values: [4]bool
		for &v, i in values {
			v = mask & (1 << uint(i)) != 0
		}
		testing.expect_value(
			t,
			formula_satisfied(reduced, values[:]),
			formula_satisfied(m.formula, values[:]),
		)
	}
}

@(test)
presolve_lex :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	fixed := new_bool_var(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	add_clause(&m, lit_not(fixed))
	add_exactly_one(&m, {a, b})
	goals := [2]Goal {
		{lits = {lit_not(fixed), a, b}, weights = {-10, 2, 2}},
		{lits = {lit_not(fixed), b}, weights = {7, -1}},
	}
	search := Search {
		presolve = true,
		lp_root  = .Full,
	}
	r, costs, solution := model_minimize_lex(&m, goals[:], search = &search)
	defer delete(costs)
	defer delete(solution)
	if !testing.expect_value(t, r, Result.Sat) {
		return
	}
	testing.expect_value(t, costs[0], -8)
	testing.expect_value(t, costs[1], 6)
	testing.expect_value(t, search.bound, -8)
	testing.expect(t, search.optimal && formula_satisfied(m.formula, solution))
}

@(test)
presolve_mixed_guards :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	fixed := new_bool_var(&m)
	e := new_bool_var(&m)
	b := new_bool_var(&m)
	x := new_int_var_from_values(&m, {-2, 1, 4})
	_ = int_ge(&m, x, 1)
	_ = int_ge(&m, x, 4)
	add_clause(&m, lit_not(fixed))
	add_int_sum(&m, {b, lit_not(fixed)}, {2, 4}, {x}, {3}, .Le, 7, {e, lit_not(fixed)})
	add_int_sum(&m, {b}, {1}, {x}, {1}, .Le, -5, {fixed})
	reduced, report := formula_presolve(&m.formula)
	defer formula_destroy(&reduced)
	testing.expect_value(t, report.before.int_linears, 2)
	testing.expect_value(t, report.after.int_linears, 1)
	for mask in 0 ..< 32 {
		values: [5]bool
		for &v, i in values {
			v = mask & (1 << uint(i)) != 0
		}
		testing.expect_value(
			t,
			formula_satisfied(reduced, values[:]),
			formula_satisfied(m.formula, values[:]),
		)
	}
}
