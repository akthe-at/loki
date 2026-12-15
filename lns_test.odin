#+private
package loki

import "core:testing"
import "core:time"

// A chain x0 - x1 - ... - x9 of binary clauses, two isolated variables, an
// integer in a sum with x9, a rule, and a goal on everything.
@(private = "file")
Chain :: struct {
	m:      Model,
	x:      [10]Literal,
	alone:  [2]Literal,
	n:      Int_Var,
	label:  Literal,
	bounds: [1]Goal_Bound,
}

@(private = "file")
chain_make :: proc(c: ^Chain) {
	m := &c.m
	for &l in c.x {
		l = new_bool_var(m)
	}
	for &l in c.alone {
		l = new_bool_var(m)
	}
	for i in 0 ..< 9 {
		add_clause(m, lit_not(c.x[i]), lit_not(c.x[i + 1]))
	}
	c.n = new_int_var(m, 0, 5)
	add_int_linear(m, {c.n}, {1}, .Le, 3, {c.x[9]})
	c.label = begin_rule(m, "r")
	add_clause(m, c.x[0], c.x[1])
	end_rule(m)
	c.bounds[0] = goal_bound_make(m, Goal{lits = c.x[:]}) // the 1 goal constraint lns_make leaves out
}

// Each kind frees its share of the fixable variables (random constraints
// whole constraints, so maybe a little more), and never a goal's slack or a
// rule label.
@(test)
lns_frees_the_right_number :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // a neighbourhood loop that never ends
	c: Chain
	defer model_destroy(&c.m)
	chain_make(&c)
	lns := lns_make(&c.m, c.bounds[:], 1, 7)
	defer lns_destroy(&lns)
	nb := int(c.m.formula.num_vars)
	slack := nb + int(c.bounds[0].slack)
	testing.expect(t, !lns.fixable[slack])
	testing.expect(t, !lns.fixable[lit_var(c.label)])
	testing.expect_value(t, len(lns.pool), nb - 1 + len(c.m.ints) - 1)

	for size in ([3]f64{0.001, 0.5, 1}) {
		for _ in 0 ..< 3 * len(Neighbourhood) {
			kind := lns.next
			lns.size[kind] = size
			testing.expect_value(t, lns_choose(&lns), kind)
			freed := 0
			for f, id in lns.free {
				if f {
					freed += 1
					testing.expectf(
						t,
						lns.fixable[id],
						"%v freed id %d, which isn't fixable",
						kind,
						id,
					)
				}
			}
			want := clamp(int(size * f64(len(lns.pool)) + 0.999999), 1, len(lns.pool))
			// Random constraints free whole ones: past want by less than the
			// most fixable variables any constraint here has (2).
			ok := freed == want
			if kind == .Random_Constraints {
				ok = want <= freed && freed < want + 2
			}
			testing.expectf(t, ok, "%v at %v freed %d, want %d", kind, size, freed, want)
		}
	}
}

// A graph neighbourhood that fits in the chain is a connected run of it:
// from any start, the chain's clauses reach the next variables first.
@(test)
lns_graph_neighbourhood_is_connected :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // a neighbourhood loop that never ends
	c: Chain
	defer model_destroy(&c.m)
	chain_make(&c)
	lns := lns_make(&c.m, c.bounds[:], 1, 3)
	defer lns_destroy(&lns)
	checked := 0
	defer testing.expectf(
		t,
		checked >= 5,
		"only %d of 20 neighbourhoods fell in the chain",
		checked,
	)
	for _ in 0 ..< 20 {
		lns.next = .Constraint_Graph
		lns.size[.Constraint_Graph] = 3.0 / f64(len(lns.pool)) // three variables
		lns_choose(&lns)
		on: [dynamic]int
		defer delete(on)
		for l, i in c.x {
			if lns.free[lit_var(l)] {
				append(&on, i)
			}
		}
		if len(on) != 3 {
			continue // started on an isolated variable, the integer or x9's sum
		}
		checked += 1
		testing.expectf(t, on[2] - on[0] == 2, "not a run of the chain: %v", on[:])
	}
}

// Holding: every fixable variable left out is held at its value in the
// snapshot (an integer by its two bound literals), and nothing else.
@(test)
lns_holds_the_rest :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // a neighbourhood loop that never ends
	c: Chain
	defer model_destroy(&c.m)
	chain_make(&c)
	lns := lns_make(&c.m, c.bounds[:], 1, 5)
	defer lns_destroy(&lns)
	s := solver_make(&c.m.formula)
	defer solver_destroy(&s)
	snap := snapshot_make(&c.m)
	defer snapshot_destroy(&snap)
	for &b, i in snap.bools {
		b = i % 2 == 0
	}
	snap.ints[c.n] = 2

	lns.next = .Random_Variables
	lns.size[.Random_Variables] = 0.5
	lns_choose(&lns)
	lns.free[lns.num_bools + int(c.n)] = false // hold the integer, whatever was chosen
	assumptions: [dynamic]Literal
	defer delete(assumptions)
	lns_hold(&lns, &s, snap, &assumptions)

	held_bools := 0
	for l in assumptions {
		v := int(lit_var(l))
		if v < lns.num_bools {
			held_bools += 1
			testing.expect(t, !lns.free[v] && lns.fixable[v])
			testing.expect_value(t, !lit_is_neg(l), snap.bools[v])
		}
	}
	want := 0
	for v in 0 ..< lns.num_bools {
		want += 1 if lns.fixable[v] && !lns.free[v] else 0
	}
	testing.expect_value(t, held_bools, want)

	// The integer: held at 2 by [n >= 2] and not [n >= 3].
	ge2, _ := solver_bound_lit(&s, c.n, 2)
	ge3, _ := solver_bound_lit(&s, c.n, 3)
	found := 0
	for l in assumptions {
		found += 1 if l == ge2 || l == lit_not(ge3) else 0
	}
	testing.expect_value(t, found, 2)

	// lns_blamed: only the try's own literals count.
	clear(&s.failed_assumptions)
	append(&s.failed_assumptions, c.label)
	testing.expect(t, !lns_blamed(&lns, &s))
	append(&s.failed_assumptions, assumptions[0])
	testing.expect(t, lns_blamed(&lns, &s))

	// A second hold forgets the first: freeing everything holds nothing.
	lns.size[.Constraint_Graph] = 1
	lns_choose(&lns)
	clear(&assumptions)
	lns_hold(&lns, &s, snap, &assumptions)
	testing.expect_value(t, len(assumptions), 0)
	testing.expect(t, !lns_blamed(&lns, &s))
}

// Random constraints with more to free than the constraints reach: the
// isolated variables come from the pool, and it ends.
@(test)
lns_random_constraints_reach_isolated_variables :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // a neighbourhood loop that never ends
	c: Chain
	defer model_destroy(&c.m)
	chain_make(&c)
	lns := lns_make(&c.m, c.bounds[:], 1, 11)
	defer lns_destroy(&lns)
	lns.next = .Random_Constraints
	lns.size[.Random_Constraints] = 1
	lns_choose(&lns)
	for l in c.alone {
		testing.expect(t, lns.free[lit_var(l)])
	}
}

// Size: up after a finished try, down after one that ran out, by steps that
// shrink, and always inside (0, 1].
@(test)
lns_learns_sizes :: proc(t: ^testing.T) {
	lns: Lns
	lns.size[.Random_Variables] = 0.5
	lns_learn(&lns, .Random_Variables, true)
	up := lns.size[.Random_Variables]
	testing.expect(t, up > 0.5)
	lns_learn(&lns, .Random_Variables, false)
	down := lns.size[.Random_Variables]
	testing.expect(t, down < up)
	testing.expectf(
		t,
		up - 0.5 > up - down,
		"steps don't shrink: +%v then -%v",
		up - 0.5,
		up - down,
	)
	testing.expect_value(t, lns.size[.Constraint_Graph], 0) // other kinds untouched
	for _ in 0 ..< 200 {
		lns_learn(&lns, .Random_Variables, true)
	}
	testing.expect(t, lns.size[.Random_Variables] <= 1)
	for _ in 0 ..< 2000 {
		lns_learn(&lns, .Random_Variables, false)
	}
	testing.expect(t, lns.size[.Random_Variables] > 0)
}

// The choices are random: the same kind at the same size frees different
// variables from one try to the next.
@(test)
lns_choices_vary :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // a neighbourhood loop that never ends
	c: Chain
	defer model_destroy(&c.m)
	chain_make(&c)
	lns := lns_make(&c.m, c.bounds[:], 1, 9)
	defer lns_destroy(&lns)
	for kind in Neighbourhood {
		if kind == .Groups {continue}
		sets: [8][dynamic]bool
		defer for set in sets {
			delete(set)
		}
		for &set in sets {
			lns.next = kind
			lns.size[kind] = 0.3
			lns_choose(&lns)
			append(&set, ..lns.free)
		}
		differ := false
		for set in sets[1:] {
			for f, i in set {
				differ ||= f != sets[0][i]
			}
		}
		testing.expectf(t, differ, "%v freed the same variables 8 times", kind)
	}
}

// LNS gets about LNS_SHARE of the work (roughly: a main piece can run past
// the turn, more so as the pieces double), and each try keeps to LNS_BUDGET.
@(test)
lns_keeps_to_its_share_and_budget :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 20 * time.Second)
	m: Model
	defer model_destroy(&m)
	n :: 300
	x: [n]Literal
	for &l in x {
		l = new_bool_var(&m)
	}
	state: u64 = 12345
	for _ in 0 ..< 3 * n {
		state = state * 6364136223846793005 + 1442695040888963407
		a := int((state >> 33) % n)
		state = state * 6364136223846793005 + 1442695040888963407
		b := int((state >> 33) % n)
		if a != b {
			add_clause(&m, lit_not(x[a]), lit_not(x[b]))
		}
	}
	// Variables in nothing: each try still holds them all, so its setup
	// is about 0.4% of its budget, and must come out of that budget.
	for _ in 0 ..< 30_000 {
		_ = new_bool_var(&m)
	}
	search := Search {
		max_deterministic_time = 1,
		max_conflicts          = 100_000, // backstop
		// No LP: its first solve at the root (lazy rows over the binary
		// clauses' at-most-ones) is an eighth of this short run, before LNS
		// has a turn, and this measures LNS's share, not the LP's.
		linearization_level    = 0,
	}
	result, _, solution := model_maximize(&m, {lits = x[:]}, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, Result.Sat)
	share := search.lns_deterministic_time / search.deterministic_time
	testing.expectf(t, abs(share - LNS_SHARE) < 0.15, "LNS took %v of the work", share)
	per_try := search.lns_deterministic_time / f64(search.lns_tries)
	testing.expectf(t, per_try <= LNS_BUDGET * 1.002, "%v per try", per_try)
	testing.expectf(
		t,
		per_try >= LNS_BUDGET * 0.5,
		"only %v per try: the tries hardly use their budget",
		per_try,
	)
}

// Literals the model made about an integer belong to it: never held on
// their own (holding [x >= 1] would hold x, freed or not), and in the
// constraint graph they stand for the integer.
@(test)
lns_integer_literals_go_with_their_integer :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second) // a neighbourhood loop that never ends
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	x := new_int_var(&m, 0, 3)
	ge := int_ge(&m, x, 1)
	eq := int_eq(&m, x, 2)
	add_clause(&m, a, ge)
	bounds := [1]Goal_Bound{goal_bound_make(&m, Goal{lits = {a}})}
	lns := lns_make(&m, bounds[:], 1, 1)
	defer lns_destroy(&lns)
	nb := int(m.formula.num_vars)
	testing.expect(t, !lns.fixable[lit_var(ge)])
	testing.expect(t, !lns.fixable[lit_var(eq)])
	testing.expect(t, lns.fixable[nb + int(x)])

	// the clause a or [x >= 1] links a to x itself
	found_x, found_ge := false, false
	for p in lns.var_start[lit_var(a)] ..< lns.var_start[lit_var(a) + 1] {
		ci := lns.var_cons[p]
		for q in lns.con_start[ci] ..< lns.con_start[ci + 1] {
			found_x ||= int(lns.con_vars[q]) == nb + int(x)
			found_ge ||= lns.con_vars[q] == i32(lit_var(ge))
		}
	}
	testing.expect(t, found_x && !found_ge)

	// Freeing x and holding the rest holds none of x's literals.
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	snap := snapshot_make(&m)
	defer snapshot_destroy(&snap)
	snap.ints[x] = 2
	for &f in lns.free {
		f = false
	}
	lns.free[nb + int(x)] = true
	assumptions: [dynamic]Literal
	defer delete(assumptions)
	lns_hold(&lns, &s, snap, &assumptions)
	for l in assumptions {
		testing.expect(t, lit_var(l) != lit_var(ge) && lit_var(l) != lit_var(eq))
	}
}

// A random constraint is freed whole: with one four-variable constraint and
// a target of two, all four go.
@(test)
lns_random_constraints_free_whole_constraints :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 10 * time.Second)
	m: Model
	defer model_destroy(&m)
	x: [4]Literal
	for &l in x {
		l = new_bool_var(&m)
	}
	add_clause(&m, ..x[:])
	bounds := [1]Goal_Bound{goal_bound_make(&m, Goal{lits = x[:]})}
	lns := lns_make(&m, bounds[:], 1, 3)
	defer lns_destroy(&lns)
	lns.next = .Random_Constraints
	lns.size[.Random_Constraints] = 0.5
	lns_choose(&lns)
	for l in x {
		testing.expect(t, lns.free[lit_var(l)])
	}
}

// An integer's hint sets the phases of the model's literals about it: [x >= v]
// true just for v up to the hint, [x == v] true just at it.
@(test)
hints_set_the_integers_literals :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 10)
	ge := [3]Literal{int_ge(&m, x, 2), int_ge(&m, x, 4), int_ge(&m, x, 6)}
	eq := [3]Literal{int_eq(&m, x, 3), int_eq(&m, x, 4), int_eq(&m, x, 5)}
	add_hint(&m, x, 4)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	hints_apply(&m, &s)
	want_ge := [3]bool{true, true, false}
	want_eq := [3]bool{false, true, false}
	for l, i in ge {
		testing.expectf(t, s.polarity[lit_var(l)] == want_ge[i], "[x >= %d] phase", 2 * i + 2)
	}
	for l, i in eq {
		testing.expectf(t, s.polarity[lit_var(l)] == want_eq[i], "[x == %d] phase", i + 3)
	}
	testing.expect_value(t, s.int_phase[x].?, 4)
}

// phases_restore after a solve that ended Sat: the solution is still on the
// trail, and the next backtrack saves its values as phases. Restoring takes it
// off first, so the restored phases are the ones the next solve tries.
@(test)
phases_restore_outlasts_the_solution_on_the_trail :: proc(t: ^testing.T) {
	f: Formula
	defer formula_destroy(&f)
	f.num_vars = 1
	s := solver_make(&f)
	defer solver_destroy(&s)
	x := lit_pos(0)

	saved: Phases
	defer phases_destroy(&saved)
	solver_set_phase(&s, x) // true
	phases_save(&s, &saved)
	solver_set_phase(&s, lit_not(x))
	testing.expect_value(t, solve(&s), Result.Sat)
	testing.expect_value(t, s.values[0], LBool.False)
	phases_restore(&s, saved) // the false solution is still on the trail
	testing.expect_value(t, solve(&s), Result.Sat)
	testing.expect_value(t, s.values[0], LBool.True)

	// phases_save after a Sat solve keeps that solution's values
	solver_set_phase(&s, lit_not(x))
	testing.expect_value(t, solve(&s), Result.Sat)
	solver_set_phase(&s, x)
	testing.expect_value(t, solve(&s), Result.Sat) // x true on the trail
	phases_save(&s, &saved)
	testing.expect(t, saved.polarity[0])
}

// A bound literal made after an integer's phase was set gets a matching
// phase too: [x >= v] true when v <= the phase.
@(test)
int_phase_reaches_bound_literals_made_later :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 10)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	solver_set_int_phase(&s, x, 6)
	low := int_lit_get(&s, x, 4) // made before indexing polarity, which they grow
	high := int_lit_get(&s, x, 8)
	testing.expect(t, s.polarity[lit_var(low)])
	testing.expect(t, !s.polarity[lit_var(high)])
}

// A solver already stopped doesn't build its LP.
@(test)
stopped_solver_builds_no_lp :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 10)
	add_int_linear(&m, {x}, nil, .Ge, 3) // something for the LP
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	s.linearization_level = 2
	stop := true
	s.stop = &stop
	testing.expect_value(t, solve(&s), Result.Unknown)
	testing.expect(t, !s.lp_ready)
}

// Position i can stay with i or rotate to (i+1)%n. Each person can
// appear once. Exhaustively check the independent combinatorial oracle.
@(test)
lns_cycles_need_every_position :: proc(t: ^testing.T) {
	for n in 2 ..= 3 {
		count := 0
		for mask in 0 ..< 1 << u32(n) {
			seen: [3]bool
			legal := true
			for i in 0 ..< n {
				person := (i + ((mask >> u32(i)) & 1)) % n
				legal &&= !seen[person]
				seen[person] = true
			}
			if legal {
				count += 1
				testing.expect(t, mask == 0 || mask == (1 << u32(n)) - 1)
			}
		}
		testing.expect_value(t, count, 2)
		m: Model
		defer model_destroy(&m)
		stay, move: [3]Literal
		ids: [6]Var
		for i in 0 ..< n {
			stay[i], move[i] = new_bool_var(&m), new_bool_var(&m)
			ids[2 * i], ids[2 * i + 1] = lit_var(stay[i]), lit_var(move[i])
			add_clause(&m, stay[i], move[i])
			add_clause(&m, lit_not(stay[i]), lit_not(move[i]))
		}
		for i in 0 ..< n {
			add_clause(&m, lit_not(move[i]), lit_not(stay[(i + 1) % n]))
		}
		goal := Goal {
			lits = stay[:n],
		}
		bounds := [1]Goal_Bound{goal_bound_make(&m, goal)}
		s := solver_make(&m.formula)
		defer solver_destroy(&s)
		testing.expect_value(t, solve_with_assumptions(&s, stay[:n]), Result.Sat)
		snap := snapshot_make(&m)
		defer snapshot_destroy(&snap)
		snapshot_save(&s, &snap)
		testing.expect_value(t, goal_cost(goal, snap), n)
		groups := [1][]Var{ids[:2 * (n - 1)]}
		lns := lns_make(&m, bounds[:], 1, 1, groups = groups[:])
		defer lns_destroy(&lns)
		fixed: [dynamic]Literal
		defer delete(fixed)
		saved: Phases
		defer phases_destroy(&saved)
		bound: Literal
		for expected in ([3]Result{.Unsat, .Unknown, .Sat}) {
			clear(&fixed)
			if expected != .Unsat {groups[0] = ids[:2 * n]}
			phases_save(&s, &saved)
			solver_phases_from(&s, snap)
			lns_choose(&lns, .Groups)
			lns_hold(&lns, &s, snap, &fixed)
			if expected == .Unsat {
				testing.expect_value(t, len(fixed), 2)
				testing.expect_value(t, solve_with_assumptions(&s, fixed[:]), Result.Sat)
				backtrack(&s, 0)
			}
			testing.expect(t, assume_at_most(&s, bounds[0], n - 1, &fixed))
			if expected == .Unsat {bound = fixed[len(fixed) - 1]}
			testing.expect_value(t, fixed[len(fixed) - 1], bound)
			s.max_deterministic_time = 1e-12 if expected == .Unknown else 0
			testing.expect_value(t, solve_with_assumptions(&s, fixed[:]), expected)
			if expected == .Sat {
				for l in move[:n] {testing.expect_value(t, s.values[lit_var(l)], LBool.True)}
			}
			phases_restore(&s, saved)
			for b, i in saved.polarity {testing.expect_value(t, s.polarity[i], b)}
			for v, i in saved.int_phase {testing.expect(t, s.int_phase[i] == v)}
			testing.expect_value(t, lns_blamed(&lns, &s), expected == .Unsat)
			testing.expect(t, !s.proven_unsat)
		}
	}
}

@(test)
lns_group_ids_survive_presolve :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	lock := new_bool_var(&m)
	b := new_bool_var(&m)
	add_clause(&m, lock)
	reduced, _ := formula_presolve(&m.formula)
	defer formula_destroy(&reduced)
	groups := [3][]Var{{lit_var(a), lit_var(lock)}, {}, {lit_var(a), lit_var(b), 999}}
	lns := lns_make(&m, nil, 0, 2, &reduced, groups[:])
	defer lns_destroy(&lns)
	lns.size[.Groups] = 1
	lns_choose(&lns, .Groups)
	testing.expect_value(t, len(lns.queue), 2)
	testing.expect(t, lns.free[lit_var(a)] && lns.free[lit_var(b)] && !lns.free[lit_var(lock)])
	search := Search {
		presolve   = true,
		lns_only   = .Groups,
		lns_groups = groups[:],
	}
	result, cost, bits := model_minimize(&m, {lits = {a, lock, b}}, search = &search)
	defer delete(bits)
	testing.expect(t, result == .Sat && search.optimal && cost == 1 && bits[lit_var(lock)])
}

@(test)
lns_success_feedback :: proc(t: ^testing.T) {
	c: Chain
	defer model_destroy(&c.m)
	chain_make(&c)
	for keep in ([2]bool{false, true}) {
		for repeat in ([2]bool{false, true}) {
			lns := lns_make(&c.m, c.bounds[:], 1, 3)
			defer lns_destroy(&lns)
			first := lns_choose(&lns)
			lns_feedback(&lns, first, .Sat, keep, repeat)
			testing.expect_value(t, lns.size[first], 0.5 if keep else 0.75)
			if repeat {
				testing.expect_value(t, lns_choose(&lns), first)
				lns_feedback(&lns, first, .Sat, keep, repeat)
			}
			// Even a second improvement must hand back the turn.
			graph := lns_choose(&lns)
			testing.expect_value(t, graph, Neighbourhood.Constraint_Graph)
			lns_feedback(&lns, graph, .Unknown, keep, repeat)
			testing.expect_value(t, lns.size[graph], 0.25)
			cons := lns_choose(&lns)
			testing.expect_value(t, cons, Neighbourhood.Random_Constraints)
			lns_feedback(&lns, cons, .Unsat, keep, repeat)
			testing.expect_value(t, lns.size[cons], 0.75)
			testing.expect_value(t, lns_choose(&lns), first)
			lns_feedback(&lns, .Groups, .Sat, keep, false)
			testing.expect_value(t, lns.size[.Groups], 0.5)
			testing.expect(t, lns.retry == nil)
		}
	}
}

@(test)
lns_restart_sizes :: proc(t: ^testing.T) {
	lns: Lns
	lns.next = .Random_Constraints
	lns_reset_size(&lns)
	lns_feedback(&lns, .Constraint_Graph, .Sat, false, false)
	lns_feedback(&lns, .Random_Variables, .Unknown, false, false)
	lns_reset_size(&lns, 0.1)
	for k in Neighbourhood {
		testing.expect_value(t, lns.size[k], 0.1)
		testing.expect_value(t, lns.changes[k], 0)
	}
	testing.expect_value(t, lns.next, Neighbourhood.Random_Constraints)
	lns_feedback(&lns, .Random_Constraints, .Unknown, true, true, true)
	lns_feedback(&lns, .Random_Constraints, .Unknown, true, true, true)
	testing.expect_value(t, lns.size[.Random_Constraints], 0.025)
	for _ in 0 ..< 20 {lns_feedback(&lns, .Random_Constraints, .Unknown, true, true, true)}
	testing.expect_value(t, lns.size[.Random_Constraints], 0.001)
	lns_feedback(&lns, .Random_Constraints, .Unsat, true, true, true)
	testing.expect(t, lns.size[.Random_Constraints] > 0.001 && lns.retry == nil)
}

// There are exactly two legal assignments. A fixed total blocks the only
// improvement even after both alternatives have been released.
@(test)
lns_dependent_total :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a, b := new_bool_var(&m), new_bool_var(&m)
	total := new_int_var(&m, 0, 1)
	label := begin_rule(&m, "choose")
	add_exactly_one(&m, {a, b})
	end_rule(&m)
	add_mixed_linear(&m, {a}, nil, {total}, {-1}, .Eq, 0)
	g := Goal {
		lits = {lit_not(b)},
	}
	gb := goal_bound_make(&m, g)
	lns := lns_make(&m, {gb}, 1, 1)
	defer lns_destroy(&lns)
	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	snap := snapshot_make(&m)
	defer snapshot_destroy(&snap)
	snap.bools[lit_var(a)] = true
	snap.bools[lit_var(label)] = true
	snap.ints[total] = 1
	lns.free[lit_var(a)] = true
	append(&lns.queue, i32(lit_var(a)))
	lns_release_alternatives(&lns, &s, snap)
	testing.expect_value(t, len(lns.queue), 2)
	testing.expect(t, lns.free[lit_var(b)] && !lns.free[lit_var(label)])
	fixed: [dynamic]Literal
	defer delete(fixed)
	for release in ([2]bool{false, true}) {
		if release {
			before := s.search_work
			lns_release_integers(&lns, &s)
			testing.expect_value(t, s.search_work - before, 3)
			testing.expect_value(t, len(lns.queue), 3)
			testing.expect(t, !lns.free[lns.num_bools + int(gb.slack)])
		}
		clear(&fixed)
		append(&fixed, label)
		lns_hold(&lns, &s, snap, &fixed)
		testing.expect(t, assume_at_most(&s, gb, 0, &fixed))
		result := solve_with_assumptions(&s, fixed[:])
		if release {
			testing.expect(
				t,
				result == .Sat && s.values[lit_var(b)] == .True && s.int_lb[total] == 0,
			)
		} else {
			testing.expect(t, result == .Unsat && lns_blamed(&lns, &s))
		}
	}
}
