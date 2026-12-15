package tests

import loki ".."
import "base:intrinsics"
import "core:testing"

// independent_set builds the largest-independent-set problem on a random
// graph with n nodes and about `edges` edges: node literals, and "not both
// ends" for every edge. Maximizing the nodes taken is the shape of a roster
// (pairwise conflicts, cover as much as you can), where the main search
// stalls and LNS keeps improving.
independent_set :: proc(m: ^loki.Model, n, edges: int) -> []loki.Literal {
	x := make([]loki.Literal, n)
	for &l in x {
		l = loki.new_bool_var(m)
	}
	state: u64 = 12345
	next :: proc(state: ^u64, below: int) -> int {
		state^ = state^ * 6364136223846793005 + 1442695040888963407
		return int((state^ >> 33) % u64(below))
	}
	for _ in 0 ..< edges {
		a, b := next(&state, n), next(&state, n)
		if a != b {
			loki.add_clause(m, loki.lit_not(x[a]), loki.lit_not(x[b]))
		}
	}
	return x
}

LNS_Run :: struct {
	value, conflicts, tries, improvements: int,
}

lns_run :: proc(t: ^testing.T, no_lns: bool, seed: u64) -> LNS_Run {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := independent_set(&m, 300, 900)
	defer delete(x)
	search := loki.Search {
		max_deterministic_time = 0.5,
		max_conflicts          = 60_000, // backstop
		no_lns                 = no_lns,
		seed                   = seed,
	}
	result, value, solution := loki.model_maximize(&m, {lits = x}, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, search.conflicts < 60_000)
	taken := 0
	for l in x {
		taken += 1 if solution[loki.lit_var(l)] else 0
	}
	testing.expect_value(t, taken, value)
	return {value, search.conflicts, search.lns_tries, search.lns_improvements}
}

// With the same budget, LNS finds a bigger set than the main search alone,
// and no_lns turns it off. Both runs are deterministic (a work budget, not a
// clock), so the comparison is the same every time.
@(test)
lns_beats_the_main_search_on_a_stall :: proc(t: ^testing.T) {
	with := lns_run(t, false, 0)
	without := lns_run(t, true, 0)
	testing.expectf(
		t,
		with.value > without.value,
		"with LNS %d, without %d",
		with.value,
		without.value,
	)
	testing.expect(t, with.tries > 0 && with.improvements > 0)
	testing.expect_value(t, without.tries, 0)
	testing.expect_value(t, without.improvements, 0)
}

// The same seed repeats the same search; another seed searches differently.
@(test)
lns_seed :: proc(t: ^testing.T) {
	a := lns_run(t, false, 1)
	b := lns_run(t, false, 1)
	c := lns_run(t, false, 2)
	testing.expectf(t, a == b, "same seed, two runs: %v and %v", a, b)
	testing.expectf(t, a.conflicts != c.conflicts, "seeds 1 and 2 searched alike: %v", a)
}

// Rules stay in force during LNS tries, and a model with nothing to hold
// still optimizes, without LNS.
@(test)
lns_keeps_rules :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := independent_set(&m, 60, 150)
	defer delete(x)
	loki.begin_rule(&m, "at most 5")
	loki.add_linear(&m, x, nil, .Le, 5)
	loki.end_rule(&m)
	search := loki.Search {
		max_conflicts = 50_000, // backstop
	}
	result, value, solution := loki.model_maximize(&m, {lits = x}, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, value, 5)
	testing.expect(t, search.optimal)

	empty: loki.Model // only the goal's own variable: nothing for LNS to hold
	defer loki.model_destroy(&empty)
	r2, cost, s2 := loki.model_minimize(&empty, {}, context.allocator, &search)
	defer delete(s2)
	testing.expect_value(t, r2, loki.Result.Sat)
	testing.expect_value(t, cost, 0)
	testing.expect_value(t, search.lns_tries, 0)
}

// Releasing one node leaves almost the whole set frozen. Releasing all
// nodes instead consumes the short search budget. Neither proves the goal.
@(test)
group_rounds_are_scoped :: proc(t: ^testing.T) {
	for width in ([2]int{1, 300}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		x := independent_set(&m, 300, 900)
		defer delete(x)
		ids: [300]loki.Var
		for l, i in x {ids[i] = loki.lit_var(l)}
		rounds: [dynamic]loki.Lns_Round
		defer delete(rounds)
		search := loki.Search {
			lns_only = .Groups,
			lns_groups = {ids[:width]},
			max_deterministic_time = 0.35,
			data = &rounds,
			on_lns_round = proc(data: rawptr, round: loki.Lns_Round) {
				append((^[dynamic]loki.Lns_Round)(data), round)
			},
		}
		result, value, solution := loki.model_maximize(&m, {lits = x}, search = &search)
		defer delete(solution)
		testing.expect_value(t, result, loki.Result.Sat)
		testing.expect(t, !search.optimal && search.proven_goals == 0 && search.bound >= value)
		testing.expect_value(t, len(rounds), search.lns_tries)
		observed := false
		for a in rounds {
			testing.expect(t, a.kind == .Groups && a.released <= width)
			if width == 1 {
				observed ||= a.local && a.result == .Unsat
			} else {
				observed ||= a.result == .Unknown && !a.local
			}
		}
		testing.expect(t, observed)
		testing.expect(t, search.lns_deterministic_time < search.deterministic_time)
	}
}

@(test)
lns_feedback_preserves_incumbent_and_budget :: proc(t: ^testing.T) {
	for repeat in ([2]bool{false, true}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		x := independent_set(&m, 300, 900)
		defer delete(x)
		rounds: [dynamic]loki.Lns_Round
		defer delete(rounds)
		search := loki.Search {
			lns_keep_size = true,
			lns_repeat = repeat,
			max_deterministic_time = 0.5,
			seed = 1,
			data = &rounds,
			on_lns_round = proc(data: rawptr, round: loki.Lns_Round) {
				append((^[dynamic]loki.Lns_Round)(data), round)
			},
		}
		result, value, bits := loki.model_maximize(&m, {lits = x}, search = &search)
		defer delete(bits)
		testing.expect(t, result == .Sat && !search.optimal && search.bound >= value)
		testing.expect(t, search.deterministic_time >= 0.5 && search.deterministic_time < 0.51)
		testing.expect(t, len(rounds) > 0 && len(rounds) == search.lns_tries)
		gain, successes := 0, 0
		for a in rounds {
			testing.expect(t, a.goal == 0 && a.fraction > 0 && a.fraction <= 1)
			testing.expect(t, a.gain >= 0 && (a.gain > 0) == (a.result == .Sat))
			if a.result == .Sat {successes += 1}
			gain += a.gain
		}
		testing.expect(t, successes == search.lns_improvements && gain > 0)
		testing.expect(t, search.first_objective + gain <= value)
	}
}

// Put the same hard objective first, last or alone. If the first goal is
// still open at the work limit, no part of the extra feedback may apply.
@(test)
lns_final_priority_scope :: proc(t: ^testing.T) {
	for placement in 0 ..< 3 {
		expected: [dynamic]loki.Lns_Round
		defer delete(expected)
		work: f64
		for scoped in ([2]bool{false, true}) {
			m: loki.Model
			defer loki.model_destroy(&m)
			x := independent_set(&m, 300, 900)
			defer delete(x)
			weights := make([]int, len(x))
			defer delete(weights)
			for &w in weights {w = -1}
			hard := loki.Goal {
				lits    = x,
				weights = weights,
			}
			goals := [2]loki.Goal{hard, {}}
			if placement == 1 {goals[0], goals[1] = goals[1], goals[0]}
			n := 1 if placement == 2 else 2
			rounds: [dynamic]loki.Lns_Round
			defer delete(rounds)
			enabled := scoped || placement != 0
			search := loki.Search {
				lns_final_only = scoped,
				lns_keep_size = enabled,
				lns_repeat = enabled,
				max_deterministic_time = 0.5,
				seed = 1,
				data = &rounds,
				on_lns_round = proc(data: rawptr, round: loki.Lns_Round) {
					append((^[dynamic]loki.Lns_Round)(data), round)
				},
			}
			if scoped && placement == 0 {
				search.lns_tuning = {
					start_fraction = 0.1,
					short          = true,
					halve          = true,
					alternatives   = true,
					free_integers  = true,
					relaxation     = true,
				}
			}
			result, costs, bits := loki.model_minimize_lex(&m, goals[:n], search = &search)
			defer delete(costs)
			defer delete(bits)
			testing.expect(t, result == .Sat && !search.optimal && search.lns_improvements > 0)
			testing.expect_value(t, search.proven_goals, 1 if placement == 1 else 0)
			for &a in rounds {a.setup, a.start_time, a.end_time, a.lp_time = 0, 0, 0, 0}
			if !scoped {
				append(&expected, ..rounds[:])
				work = search.deterministic_time
				continue
			}
			testing.expect_value(t, search.deterministic_time, work)
			testing.expect_value(t, len(rounds), len(expected))
			for a, i in rounds[:min(len(expected), len(rounds))] {
				testing.expect_value(t, a, expected[i])
			}
		}
	}
}

@(test)
lns_productivity_limits :: proc(t: ^testing.T) {
	for active in ([2]bool{false, true}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		x := independent_set(&m, 300, 900)
		defer delete(x)
		rounds: [dynamic]loki.Lns_Round
		defer delete(rounds)
		search := loki.Search {
			max_deterministic_time = 0.35,
			lns_tuning = {
				start_fraction = 0.1,
				short = true,
				free_integers = true,
				relaxation = true,
				alternatives = true,
				halve = true,
			},
			data = &rounds,
			on_lns_round = proc(data: rawptr, a: loki.Lns_Round) {
				append((^[dynamic]loki.Lns_Round)(data), a)
			},
		}
		weights := make([]int, len(x))
		defer delete(weights)
		for &w in weights {w = -1}
		hard := loki.Goal {
			lits    = x,
			weights = weights,
		}
		goals := [2]loki.Goal{hard, {}}
		if active {goals[0], goals[1] = goals[1], goals[0]}
		result, costs, bits := loki.model_minimize_lex(&m, goals[:], search = &search)
		defer delete(costs)
		defer delete(bits)
		testing.expect(t, result == .Sat && !search.optimal)
		testing.expect(t, search.deterministic_time >= 0.35 && search.deterministic_time < 0.36)
		k := 1 if active else 0
		testing.expect_value(t, search.proven_goals, k)
		taken := 0
		for l in x {if loki.lit_is_true(l, bits) {taken += 1}}
		testing.expect_value(t, costs[k], -taken)
		if !testing.expect(t, len(rounds) > 0) {return}
		testing.expect_value(t, rounds[0].fraction, 0.1 if active else 0.5)
		for a in rounds {
			testing.expect_value(t, a.goal, k)
			testing.expect(
				t,
				a.work >= a.setup_work && a.released <= a.selected && a.selected <= a.pool,
			)
			if active {
				testing.expect(t, a.work < 0.012)
				if a.result == .Unknown {
					testing.expect_value(t, a.next_fraction, max(0.001, a.fraction / 2))
				}
			}
		}
	}
}

// Cancellation between grouped attempts must return the best saved witness.
@(test)
lns_tuning_cancel :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := independent_set(&m, 300, 900)
	defer delete(x)
	loki.begin_rule(&m, "required")
	loki.add_clause(&m, loki.lit_not(x[0]))
	loki.end_rule(&m)
	loki.add_hint(&m, x[0], true)
	ids: [300]loki.Var
	for l, i in x {ids[i] = loki.lit_var(l)}
	stop := false
	search := loki.Search {
		lns_tuning = {
			start_fraction = 0.1,
			short = true,
			alternatives = true,
			free_integers = true,
			relaxation = true,
		},
		lns_only = .Groups,
		lns_groups = {ids[:150], ids[150:]},
		stop = &stop,
		data = &stop,
		on_lns_round = proc(data: rawptr, round: loki.Lns_Round) {
			intrinsics.atomic_store((^bool)(data), true)
		},
	}
	result, value, bits := loki.model_maximize(&m, {lits = x}, search = &search)
	defer delete(bits)
	testing.expect(t, result == .Sat && !search.optimal && stop && search.bound >= value)
	testing.expect(t, search.lns_tries >= 1 && search.lns_tries <= 2)
	testing.expect(t, !loki.lit_is_true(x[0], bits) && value >= search.first_objective)
	taken := 0
	for l in x {if loki.lit_is_true(l, bits) {taken += 1}}
	testing.expect_value(t, taken, value)
}
