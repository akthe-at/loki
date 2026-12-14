package tests

import loki ".."
import "core:log"
import "core:testing"
import "core:time"

// Each test that stops a search also sets a second, looser limit as a
// backstop: if the limit under test were broken, the test fails in a few
// seconds instead of hanging.

// skip_pigeons adds n + 1 pigeons and n holes, at most one pigeon per hole,
// where a pigeon may skip instead of taking a hole. It returns the skip
// literals: minimizing how many skip is 1, and proving that none can't skip
// is the pigeonhole problem, far too hard for clause learning at n = 10. With
// sums (as_sums), the LP proves it at once: n + 1 pigeons need a hole or a
// skip, n holes take at most n.
skip_pigeons :: proc(m: ^loki.Model, n: int, as_sums: bool) -> []loki.Literal {
	p := make([][]loki.Literal, n + 1)
	defer {
		for row in p {
			delete(row)
		}
		delete(p)
	}
	skips := make([]loki.Literal, n + 1)
	for &row, i in p {
		row = make([]loki.Literal, n + 1)
		for &l in row[:n] {
			l = loki.new_bool_var(m)
		}
		skips[i] = loki.new_bool_var(m)
		row[n] = skips[i]
		if as_sums {
			loki.add_linear(m, row, nil, .Ge, 1)
		} else {
			loki.add_clause(m, ..row)
		}
	}
	hole := make([]loki.Literal, n + 1)
	defer delete(hole)
	for h in 0 ..< n {
		for i in 0 ..< n + 1 {
			hole[i] = p[i][h]
		}
		if as_sums {
			loki.add_linear(m, hole, nil, .Le, 1)
		} else {
			for i in 0 ..< n + 1 {
				for j in i + 1 ..< n + 1 {
					loki.add_clause(m, loki.lit_not(p[i][h]), loki.lit_not(p[j][h]))
				}
			}
		}
	}
	return skips
}

// Solutions as on_solution saw them.
Seen :: struct {
	costs: [dynamic]int,
}

record :: proc(data: rawptr, costs: []int) {
	seen := (^Seen)(data)
	append(&seen.costs, costs[0])
}

@(test)
search_conflict_limit_keeps_the_best_so_far :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second) // if a loop ignored the limits
	m: loki.Model
	defer loki.model_destroy(&m)
	skips := skip_pigeons(&m, 10, false)
	defer delete(skips)
	seen: Seen
	defer delete(seen.costs)
	search := loki.Search {
		max_conflicts = 1000,
		time_limit    = 5 * time.Second, // backstop
		on_solution   = record,
		data          = &seen,
	}
	result, cost, solution := loki.model_minimize(&m, {lits = skips}, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, search.conflicts, 1000)
	testing.expect(t, !search.optimal)
	testing.expect(t, cost >= 1)
	testing.expectf(
		t,
		0 <= search.bound && search.bound < cost,
		"bound %d, cost %d",
		search.bound,
		cost,
	)

	// every solution reported, each better than the last, the last returned
	testing.expect_value(t, search.solutions, len(seen.costs))
	testing.expect(t, len(seen.costs) >= 1)
	for i in 1 ..< len(seen.costs) {
		testing.expect(t, seen.costs[i] < seen.costs[i - 1])
	}
	if len(seen.costs) > 0 {
		testing.expect_value(t, seen.costs[len(seen.costs) - 1], cost)
	}
	skipped := 0
	for l in skips {
		skipped += 1 if solution[loki.lit_var(l)] else 0
	}
	testing.expect_value(t, skipped, cost)
}

@(test)
search_time_limit_covers_the_whole_call :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second) // if a loop ignored the limits
	// Without LNS, one long round must stop at the limit by itself; with it,
	// the rounds are short, but the limit still covers all of them.
	for no_lns in ([2]bool{true, false}) {
		m: loki.Model
		defer loki.model_destroy(&m)
		skips := skip_pigeons(&m, 10, false)
		defer delete(skips)
		search := loki.Search {
			time_limit    = 100 * time.Millisecond,
			max_conflicts = 20_000, // backstop
			no_lns        = no_lns,
		}
		start := time.tick_now()
		result, _, solution := loki.model_minimize(&m, {lits = skips}, context.allocator, &search)
		defer delete(solution)
		elapsed := time.tick_since(start)
		testing.expect_value(t, result, loki.Result.Sat)
		testing.expect(t, !search.optimal)
		testing.expectf(t, elapsed < time.Second, "no_lns %v: took %v", no_lns, elapsed)
		testing.expectf(t, search.conflicts < 20_000, "no_lns %v: ran to the backstop", no_lns)
	}
}

// Stopped before the first solution: Unknown, nothing found, no solution.
@(test)
search_stop_flag_before_any_solution :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	skips := skip_pigeons(&m, 10, false)
	defer delete(skips)
	stop := true
	search := loki.Search {
		stop          = &stop,
		max_conflicts = 100_000, // backstop
		solutions     = 7, // a report from an earlier call: reset
	}
	result, cost, solution := loki.model_minimize(&m, {lits = skips}, context.allocator, &search)
	testing.expect_value(t, result, loki.Result.Unknown)
	testing.expect(t, solution == nil)
	testing.expect_value(t, cost, 0)
	testing.expect_value(t, search.solutions, 0)
	testing.expect(t, !search.optimal)

	// The bound is what level 0 knows: for model_maximize, every pigeon
	// could stay, so at most 11.
	stay := make([]loki.Literal, len(skips))
	defer delete(stay)
	for l, i in skips {
		stay[i] = loki.lit_not(l)
	}
	r2, _, s2 := loki.model_maximize(&m, {lits = stay}, context.allocator, &search)
	testing.expect_value(t, r2, loki.Result.Unknown)
	testing.expect(t, s2 == nil)
	testing.expect_value(t, search.bound, 11)
}

// A search that ends on its own is optimal, with the bound at the cost.
@(test)
search_reports_an_optimum :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	skips := skip_pigeons(&m, 3, false)
	defer delete(skips)
	search := loki.Search {
		max_conflicts = 100_000, // backstop
		bound         = -5, // a report from an earlier call: replaced
	}
	result, cost, solution := loki.model_minimize(&m, {lits = skips}, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, cost, 1)
	testing.expect(t, search.optimal)
	testing.expect_value(t, search.bound, 1)
	testing.expect(t, search.solutions >= 1)
	testing.expect(t, search.conflicts < 100_000)
}

// model_maximize reports values: rising, and a bound above them.
@(test)
search_maximize_reports_values :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second) // if a loop ignored the limits
	m: loki.Model
	defer loki.model_destroy(&m)
	skips := skip_pigeons(&m, 10, false)
	defer delete(skips)
	// Take as many holes as possible: count the pigeons that don't skip.
	stay := make([]loki.Literal, len(skips))
	defer delete(stay)
	for l, i in skips {
		stay[i] = loki.lit_not(l)
	}
	seen: Seen
	defer delete(seen.costs)
	search := loki.Search {
		max_conflicts = 1000,
		time_limit    = 5 * time.Second, // backstop
		on_solution   = record,
		data          = &seen,
	}
	result, value, solution := loki.model_maximize(&m, {lits = stay}, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, !search.optimal)
	testing.expect(t, value <= 10)
	testing.expectf(
		t,
		value < search.bound && search.bound <= 11,
		"bound %d, value %d",
		search.bound,
		value,
	)
	testing.expect(t, len(seen.costs) >= 1)
	for i in 1 ..< len(seen.costs) {
		testing.expect(t, seen.costs[i] > seen.costs[i - 1])
	}
	if len(seen.costs) > 0 {
		testing.expect_value(t, seen.costs[len(seen.costs) - 1], value)
	}

	// and when it finishes, the bound is the value
	small: loki.Model
	defer loki.model_destroy(&small)
	few := skip_pigeons(&small, 3, false)
	defer delete(few)
	for &l in few {
		l = loki.lit_not(l)
	}
	done := loki.Search {
		max_conflicts = 100_000, // backstop
	}
	r2, v2, s2 := loki.model_maximize(&small, {lits = few}, context.allocator, &done)
	defer delete(s2)
	testing.expect_value(t, r2, loki.Result.Sat)
	testing.expect_value(t, v2, 3)
	testing.expect(t, done.optimal)
	testing.expect_value(t, done.bound, 3)
}

// linearization_level reaches the solver: with the sums in an LP the optimum
// is proven at once; without (level 0) the same budget runs out. The default,
// level 1, has an LP here: the goal's bound is an integer constraint.
@(test)
search_linearization_level :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second) // if a loop ignored the limits
	levels := []struct {
		level:   Maybe(int),
		optimal: bool,
	}{{2, true}, {0, false}, {nil, true}}
	for c in levels {
		m: loki.Model
		skips := skip_pigeons(&m, 10, true)
		search := loki.Search {
			linearization_level = c.level,
			max_conflicts       = 2000,
			time_limit          = 5 * time.Second, // backstop
		}
		result, cost, solution := loki.model_minimize(
			&m,
			{lits = skips},
			context.allocator,
			&search,
		)
		testing.expectf(t, result == .Sat, "level %v: %v", c.level, result)
		testing.expectf(
			t,
			search.optimal == c.optimal,
			"level %v: optimal %v",
			c.level,
			search.optimal,
		)
		if c.optimal {
			testing.expectf(
				t,
				cost == 1 && search.bound == 1,
				"level %v: cost %d bound %d",
				c.level,
				cost,
				search.bound,
			)
		}
		delete(solution)
		delete(skips)
		loki.model_destroy(&m)
	}
}

@(test)
search_deterministic_limit_covers_the_whole_call :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second) // if a loop ignored the limits
	m: loki.Model
	defer loki.model_destroy(&m)
	skips := skip_pigeons(&m, 10, false)
	defer delete(skips)
	search := loki.Search {
		max_deterministic_time = 0.05,
		max_conflicts          = 20_000, // backstop
	}
	result, _, solution := loki.model_minimize(&m, {lits = skips}, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, !search.optimal)
	d := search.deterministic_time
	testing.expectf(t, 0.05 <= d && d < 0.06, "stopped at %v", d)
	testing.expect(t, search.conflicts < 20_000)
}

// planted_3sat adds n variables and 4.2 n random 3-literal clauses that a
// hidden assignment satisfies (each clause has a literal that agrees with
// it): Sat, but it takes clause learning real work to find a solution.
planted_3sat :: proc(m: ^loki.Model, n: int, seed: u64) {
	state := seed
	next :: proc(state: ^u64, below: int) -> int {
		state^ = state^ * 6364136223846793005 + 1442695040888963407
		return int((state^ >> 33) % u64(below))
	}
	x := make([]loki.Literal, n)
	defer delete(x)
	hidden := make([]bool, n)
	defer delete(hidden)
	for i in 0 ..< n {
		x[i] = loki.new_bool_var(m)
		hidden[i] = next(&state, 2) == 1
	}
	for _ in 0 ..< n * 42 / 10 {
		c: [3]loki.Literal
		for {
			agrees := false
			for &l in c {
				v := next(&state, n)
				positive := next(&state, 2) == 1
				l = x[v] if positive else loki.lit_not(x[v])
				agrees ||= positive == hidden[v]
			}
			if agrees {
				break
			}
		}
		loki.add_clause(m, ..c[:])
	}
}

// The budget covers every round: a first solution that takes work leaves
// less for the rest.
@(test)
search_deterministic_limit_counts_every_round :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second) // if a loop ignored the limits
	m: loki.Model
	defer loki.model_destroy(&m)
	planted_3sat(&m, 250, 7)
	skips := skip_pigeons(&m, 10, false)
	defer delete(skips)
	search := loki.Search {
		max_deterministic_time = 0.05,
		max_conflicts          = 20_000, // backstop
	}
	result, _, solution := loki.model_minimize(&m, {lits = skips}, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	d := search.deterministic_time
	testing.expectf(t, 0.05 <= d && d < 0.0505, "stopped at %v", d)
}

// With no limits, the call runs until the optimum is proven, however many
// pieces the main search needs between LNS tries: 9 pigeons in 8 holes takes
// several, each running out of its budget. The main search alone proves it in
// about 0.6 of deterministic time; with LNS's share, the LP's (it gets the
// holes' at-most-ones, but can't bound this without the pigeons' clauses,
// which wait for level 2) and the main search's pieces growing as they run
// out, it takes about 4.0 (about 6.2 if the pieces didn't grow). Over 5
// means the main search gets too little room for its proof.
@(test)
search_without_limits_proves_the_optimum :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 20 * time.Second)
	m: loki.Model
	defer loki.model_destroy(&m)
	skips := skip_pigeons(&m, 8, false)
	defer delete(skips)
	search: loki.Search
	result, cost, solution := loki.model_minimize(&m, {lits = skips}, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, cost, 1)
	testing.expect(t, search.optimal)
	testing.expect_value(t, search.bound, 1)
	main_time := search.deterministic_time - search.lns_deterministic_time
	testing.expectf(
		t,
		main_time > 0.3,
		"the main search took only %v: the test needs several pieces",
		main_time,
	)
	testing.expectf(
		t,
		search.deterministic_time < 5,
		"the proof took %v",
		search.deterministic_time,
	)
}

// The time limit covers the whole call, setting up included: when building
// the goal and the solver takes longer than the limit, no search happens.
@(test)
search_time_limit_counts_the_setup :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second)
	m: loki.Model
	defer loki.model_destroy(&m)
	lits := make([]loki.Literal, 300_000)
	defer delete(lits)
	for &l in lits {
		l = loki.new_bool_var(&m)
	}
	search := loki.Search {
		time_limit    = time.Millisecond,
		max_conflicts = 1000, // backstop
	}
	start := time.tick_now()
	result, _, solution := loki.model_maximize(&m, {lits = lits}, context.allocator, &search)
	defer delete(solution)
	setup := time.tick_since(start)
	if setup < 5 * time.Millisecond {
		log.infof("set up in %v: too fast for this test to tell", setup)
		return
	}
	testing.expect_value(t, result, loki.Result.Unknown)
	testing.expect_value(t, search.conflicts, 0)
	// only the solver's first look at the goal's constraint: no search
	testing.expectf(
		t,
		search.deterministic_time < 1e-6,
		"searched for %v",
		search.deterministic_time,
	)
}

// A limit while lowering the second goal: the first goal is done and stays
// at its optimum, the bound is still the first goal's, and the answer is the
// best so far, not optimal.
@(test)
search_lex_stopped_on_a_later_goal :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second)
	m: loki.Model
	defer loki.model_destroy(&m)
	skips := skip_pigeons(&m, 10, false)
	defer delete(skips)
	a := loki.new_bool_var(&m)
	b := loki.new_bool_var(&m)
	loki.add_clause(&m, a)
	loki.add_clause(&m, b)
	first := loki.Goal {
		lits    = {a, b},
		weights = {1, 2},
	} // always 3
	search := loki.Search {
		max_conflicts = 2000,
	}
	goals := []loki.Goal{first, {lits = skips}}
	result, costs, solution := loki.model_minimize_lex(&m, goals, context.allocator, &search)
	defer delete(costs)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, costs[0], 3)
	testing.expect(t, costs[1] >= 1)
	testing.expect_value(t, search.bound, 3)
	testing.expect_value(t, search.proven_goals, 1)
	testing.expect(t, !search.optimal)
	testing.expect_value(t, search.conflicts, 2000)
}

// With lp_root = .Full, the root LP takes at most a share of a short
// deterministic budget, not the whole of it. The root LP of this independent
// set (2,000 nodes, 6,000 random edges, all of them clauses) needs about 1
// unit, more than the 0.6 the call has: given all of it, it would end the
// call with no solution, though any set of nodes is one away.
@(test)
search_full_root_leaves_the_search_a_short_budget :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second) // if a loop ignored the limits
	m: loki.Model
	defer loki.model_destroy(&m)
	N :: 2000
	x := make([]loki.Literal, N)
	defer delete(x)
	for &l in x {
		l = loki.new_bool_var(&m)
	}
	state: u64 = 12345
	for _ in 0 ..< 3 * N {
		state = state * 6364136223846793005 + 1442695040888963407
		a := int((state >> 33) % N)
		state = state * 6364136223846793005 + 1442695040888963407
		b := int((state >> 33) % N)
		if a != b {
			loki.add_clause(&m, loki.lit_not(x[a]), loki.lit_not(x[b]))
		}
	}
	search := loki.Search {
		max_deterministic_time = 0.6,
		max_conflicts          = 200_000, // backstop
		linearization_level    = 2,
		lp_root                = .Full,
	}
	result, _, solution := loki.model_maximize(&m, {lits = x}, context.allocator, &search)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, search.solutions > 0)
	testing.expect(t, !search.optimal)
	d := search.deterministic_time
	testing.expectf(t, 0.6 <= d && d < 0.7, "stopped at %v", d)
}
