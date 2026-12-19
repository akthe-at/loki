package capi

import loki ".."
import "core:math"
import "core:mem"
import "core:testing"
import "core:time"

@(private = "file")
begin_tracking :: proc(t: ^mem.Tracking_Allocator) {
	mem.tracking_allocator_init(t, context.allocator)
	capi_allocator = mem.tracking_allocator(t)
}

@(private = "file")
end_tracking :: proc(t: ^testing.T, track: ^mem.Tracking_Allocator) {
	capi_allocator = {}
	testing.expectf(
		t,
		len(track.allocation_map) == 0,
		"%d allocations not freed",
		len(track.allocation_map),
	)
	testing.expectf(t, len(track.bad_free_array) == 0, "%d bad frees", len(track.bad_free_array))
	mem.tracking_allocator_destroy(track)
}

// pigeons puts pigeons pigeons into holes holes, at most one per hole, with
// the at-most-ones as pairwise clauses so that no LP or clique sees them.
// Every pigeon sits in a hole, or, if escapable, is let off at a cost of 1: it
// returns the "let off" literals, the objective. With escapable false and more
// pigeons than holes it is the pigeonhole problem: Unsat, and far too hard to
// prove with 13 pigeons in 12 holes. With escapable true the optimum is
// pigeons - holes, and proving it is just as hard.
@(private = "file")
pigeons :: proc(h: ^Handle, pigeons, holes: int, escapable: bool) -> [dynamic]i32 {
	in_hole := make([][]i32, pigeons)
	defer {
		for row in in_hole {
			delete(row)
		}
		delete(in_hole)
	}
	off: [dynamic]i32
	for p in 0 ..< pigeons {
		in_hole[p] = make([]i32, holes)
		for &x in in_hole[p] {
			x = loki_new_bool(h)
		}
		some: [dynamic]i32
		defer delete(some)
		append(&some, ..in_hole[p])
		if escapable {
			x := loki_new_bool(h)
			append(&off, x)
			append(&some, x)
		}
		loki_add_clause(h, raw_data(some), i32(len(some)))
	}
	for hole in 0 ..< holes {
		for p in 0 ..< pigeons {
			for q in p + 1 ..< pigeons {
				pair := [2]i32{-in_hole[p][hole], -in_hole[q][hole]}
				loki_add_clause(h, raw_data(pair[:]), 2)
			}
		}
	}
	return off
}

// opt is o with its size set, as LOKI_OPTIONS_INIT does in C.
@(private = "file")
opt :: proc(o: Options) -> Options {
	o := o
	o.size = size_of(Options)
	return o
}

@(test)
capi_options_are_checked :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	a := loki_new_bool(h)
	lits := []i32{a}
	testing.expect_value(t, loki_solve_opts(h, nil), SAT)
	zero := opt({})
	testing.expect_value(t, loki_solve_opts(h, &zero), SAT)

	bad := []Options {
		{}, // no size
		{size = 47},
		{size = 49},
		opt({time_limit = -1}),
		opt({time_limit = math.nan_f64()}),
		opt({time_limit = math.inf_f64(1)}),
		opt({time_limit = 1e9}),
		opt({max_work = -0.5}),
		opt({max_work = math.nan_f64()}),
		opt({max_conflicts = -1}),
		opt({prioritize_hints = -1}),
		opt({prioritize_hints = 2}),
		opt({initial_search = -1}),
		opt({initial_search = 4}),
		opt({profile = 9}),
		opt({profile = -1}),
	}
	for &o in bad {
		testing.expectf(t, loki_solve_opts(h, &o) == ERR_ARGUMENT, "solve accepted %v", o)
		testing.expectf(
			t,
			loki_minimize_opts(h, raw_data(lits), nil, 1, nil, nil, 0, &o) == ERR_ARGUMENT,
			"minimize accepted %v",
			o,
		)
		testing.expectf(
			t,
			loki_maximize_opts(h, raw_data(lits), nil, 1, nil, nil, 0, &o) == ERR_ARGUMENT,
			"maximize accepted %v",
			o,
		)
	}
	testing.expect_value(t, string(loki_last_error(h)), "loki_maximize_opts: unknown profile -1")
	// A refused call changes nothing: the solution of the last good one stays.
	testing.expectf(t, loki_value(h, a) >= 0, "the solution is gone: %s", loki_last_error(h))
	testing.expect_value(t, loki_solve_opts(nil, &zero), ERR_NULL)
	testing.expect_value(t, loki_minimize_opts(nil, nil, nil, 0, nil, nil, 0, &zero), ERR_NULL)
}

@(test)
capi_adaptive_options :: proc(t: ^testing.T) {
	for size in OPTIONS_SIZES {
		o := Options {
			size    = size,
			profile = PROFILE_ADAPTIVE,
			seed    = 1,
		}
		plain, single, ranked: loki.Search
		testing.expect_value(t, read_options(nil, #procedure, &o, &plain), OK)
		testing.expect_value(t, plain.initial_search, .Default)
		testing.expect(t, !plain.lns_tuning.short)
		testing.expect_value(t, read_options(nil, #procedure, &o, &single, 1), OK)
		testing.expect_value(t, single.initial_search, .Selective)
		testing.expect_value(t, single.lns_tuning, loki.Lns_Tuning{short = true})
		testing.expect_value(t, read_options(nil, #procedure, &o, &ranked, 3), OK)
		testing.expect_value(t, ranked.initial_search, .Relaxation)
		testing.expect(t, ranked.presolve && ranked.lp_root == .Full)
		testing.expect_value(
			t,
			ranked.lns_tuning,
			loki.Lns_Tuning {
				short = true,
				start_fraction = 0.5,
				free_integers = true,
				alternatives = true,
				relaxation = true,
			},
		)
		for s in ([]loki.Search{single, ranked}) {
			testing.expect(t, s.lns_final_only && s.lns_keep_size && s.lns_repeat && s.seed == 1)
		}
		testing.expect_value(t, ranked.lp_bounds, .Default)
		o.profile = PROFILE_BOUNDS
		strong: loki.Search
		testing.expect_value(t, read_options(nil, #procedure, &o, &strong, 3), OK)
		testing.expect_value(t, strong.lp_bounds, .Adaptive)
		testing.expect_value(t, strong.lns_tuning, ranked.lns_tuning)
		testing.expect_value(t, strong.partition_budget, f64(0))
		o.profile = PROFILE_PARTITION
		one, many: loki.Search
		testing.expect_value(t, read_options(nil, #procedure, &o, &one, 1), OK)
		testing.expect_value(t, read_options(nil, #procedure, &o, &many, 3), OK)
		testing.expect_value(t, one.partition_budget, f64(0))
		testing.expect_value(t, many.partition_budget, f64(0.025))
		testing.expect_value(t, many.lp_bounds, .Adaptive)
		testing.expect_value(t, many.lns_tuning, ranked.lns_tuning)
		testing.expect_value(t, many.lp_branch_budget, f64(0))
		o.profile = PROFILE_BRANCH
		branch: loki.Search
		testing.expect_value(t, read_options(nil, #procedure, &o, &branch, 3), OK)
		testing.expect(
			t,
			branch.lp_branch_budget > 0 && branch.partition_budget == many.partition_budget,
		)
		o.initial_search = INITIAL_COEFFICIENTS
		o.prioritize_hints = 1
		override: loki.Search
		testing.expect_value(t, read_options(nil, #procedure, &o, &override, 2), OK)
		testing.expect_value(t, override.prioritize_hints, size >= 64)
		testing.expect_value(
			t,
			override.initial_search,
			.Coefficients if size >= 56 else .Relaxation,
		)
	}
}

@(test)
capi_optimal_and_bound :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	bound: i64
	testing.expect_value(t, loki_optimal(h), ERR_NO_SOLUTION)
	testing.expect_value(t, loki_objective_bound(h, &bound), ERR_NO_SOLUTION)

	x := loki_new_int(h, 0, 5)
	y := loki_new_int(h, 0, 5)
	vars := []i32{x, y}
	coefs := []i64{3, 2}
	testing.expect_value(t, loki_add_int_linear(h, raw_data(vars), nil, 2, GE, 4), OK)

	// Each profile finds and proves the same optimum.
	for profile in ([]i32{PROFILE_DEFAULT, PROFILE_COVERAGE, PROFILE_FULL_ROOT, PROFILE_ADAPTIVE, PROFILE_BOUNDS, PROFILE_PARTITION, PROFILE_BRANCH, PROFILE_BINARY_TREE, PROFILE_BINARY_AUTO}) {
		o := opt({profile = profile, seed = 7})
		testing.expect_value(
			t,
			loki_minimize_opts(h, nil, nil, 0, raw_data(vars), raw_data(coefs), 2, &o),
			SAT,
		)
		value: i64
		testing.expect_value(t, loki_objective_value(h, &value), OK)
		testing.expect_value(t, value, 8)
		testing.expect_value(t, loki_optimal(h), 1)
		testing.expect_value(t, loki_objective_bound(h, &bound), OK)
		testing.expect_value(t, bound, 8)
	}

	// Maximizing: the bound is an upper one.
	testing.expect_value(
		t,
		loki_maximize_opts(h, nil, nil, 0, raw_data(vars), raw_data(coefs), 2, nil),
		SAT,
	)
	testing.expect_value(t, loki_objective_bound(h, &bound), OK)
	testing.expect_value(t, bound, 25)
	testing.expect_value(t, loki_objective_bound(h, nil), ERR_NULL)

	// Any change to the model, or a plain solve, drops both.
	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect_value(t, loki_optimal(h), ERR_NO_SOLUTION)
	testing.expect_value(t, loki_objective_bound(h, &bound), ERR_NO_SOLUTION)
	testing.expect_value(t, loki_optimal(nil), ERR_NULL)
}

@(test)
capi_limits_stop_a_solve :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	off := pigeons(h, 13, 12, false)
	delete(off)

	o := opt({max_conflicts = 200})
	testing.expect_value(t, loki_solve_opts(h, &o), UNKNOWN)
	testing.expect_value(t, loki_value(h, 1), ERR_NO_SOLUTION)
	o = opt({max_work = 0.01})
	testing.expect_value(t, loki_solve_opts(h, &o), UNKNOWN)
	o = opt({time_limit = 0.05})
	testing.expect_value(t, loki_solve_opts(h, &o), UNKNOWN)
}

@(test)
capi_stop_flag :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	loki_stop_request(nil)
	loki_stop_free(nil)

	h := loki_model_new()
	defer loki_model_free(h)
	off := pigeons(h, 4, 3, true)
	defer delete(off)

	stop := loki_stop_new()
	defer loki_stop_free(stop)
	o := opt({stop = stop})
	// Not set yet: the solve runs to the end.
	testing.expect_value(t, loki_solve_opts(h, &o), SAT)
	testing.expect_value(
		t,
		loki_minimize_opts(h, raw_data(off[:]), nil, i32(len(off)), nil, nil, 0, &o),
		SAT,
	)
	testing.expect_value(t, loki_optimal(h), 1)

	// Set before the call: it stops at once, but the bound of the goal
	// alone is still known.
	loki_stop_request(stop)
	testing.expect_value(t, loki_solve_opts(h, &o), UNKNOWN)
	testing.expect_value(
		t,
		loki_minimize_opts(h, raw_data(off[:]), nil, i32(len(off)), nil, nil, 0, &o),
		UNKNOWN,
	)
	testing.expect_value(t, loki_optimal(h), ERR_NO_SOLUTION)
	bound: i64
	testing.expect_value(t, loki_objective_bound(h, &bound), OK)
	testing.expect_value(t, bound, 0)
}

// After an optimization says SAT, loki_first_solution_time and
// loki_solution_count report how soon it found a solution and how many better
// ones it found. An UNKNOWN, a plain solve or a change to the model drops them.
@(test)
capi_first_solution_time_and_count :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	seconds: f64
	count: i64
	testing.expect_value(t, loki_first_solution_time(h, &seconds), ERR_NO_SOLUTION)
	testing.expect_value(t, loki_solution_count(h, &count), ERR_NO_SOLUTION)

	off := pigeons(h, 6, 5, true)
	defer delete(off)
	start := time.tick_now()
	testing.expect_value(
		t,
		loki_minimize_opts(h, raw_data(off[:]), nil, i32(len(off)), nil, nil, 0, nil),
		SAT,
	)
	elapsed := time.duration_seconds(time.tick_since(start))
	testing.expect_value(t, loki_first_solution_time(h, &seconds), OK)
	testing.expectf(
		t,
		seconds > 0 && seconds <= elapsed,
		"first solution at %fs, call took %fs",
		seconds,
		elapsed,
	)
	testing.expect_value(t, loki_solution_count(h, &count), OK)
	testing.expectf(t, count >= 1, "%d solutions", count)
	testing.expect_value(t, loki_first_solution_time(h, nil), ERR_NULL)
	testing.expect_value(t, loki_solution_count(h, nil), ERR_NULL)
	testing.expect_value(t, loki_first_solution_time(nil, &seconds), ERR_NULL)
	testing.expect_value(t, loki_solution_count(nil, &count), ERR_NULL)

	// Maximizing and loki_minimize_lex report them too.
	testing.expect_value(
		t,
		loki_maximize_opts(h, raw_data(off[:]), nil, i32(len(off)), nil, nil, 0, nil),
		SAT,
	)
	testing.expect_value(t, loki_first_solution_time(h, &seconds), OK)
	testing.expect_value(t, loki_solution_count(h, &count), OK)
	testing.expectf(t, count >= 1, "%d solutions", count)
	goal := one_goal(raw_data(off[:]), nil, i32(len(off)), nil, nil, 0)
	testing.expect_value(t, loki_minimize_lex(h, &goal[0], 1, nil), SAT)
	testing.expect_value(t, loki_first_solution_time(h, &seconds), OK)
	testing.expect_value(t, loki_solution_count(h, &count), OK)

	// A plain solve drops them, and so does any change to the model.
	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect_value(t, loki_first_solution_time(h, &seconds), ERR_NO_SOLUTION)
	testing.expect_value(t, loki_solution_count(h, &count), ERR_NO_SOLUTION)
	testing.expect_value(
		t,
		loki_minimize_opts(h, raw_data(off[:]), nil, i32(len(off)), nil, nil, 0, nil),
		SAT,
	)
	loki_new_bool(h)
	testing.expect_value(t, loki_first_solution_time(h, &seconds), ERR_NO_SOLUTION)
	testing.expect_value(t, loki_solution_count(h, &count), ERR_NO_SOLUTION)

	// An optimization that found nothing has nothing to report.
	testing.expect_value(
		t,
		loki_minimize_opts(h, raw_data(off[:]), nil, i32(len(off)), nil, nil, 0, nil),
		SAT,
	)
	stop := loki_stop_new()
	defer loki_stop_free(stop)
	loki_stop_request(stop)
	o := opt({stop = stop})
	testing.expect_value(
		t,
		loki_minimize_opts(h, raw_data(off[:]), nil, i32(len(off)), nil, nil, 0, &o),
		UNKNOWN,
	)
	testing.expect_value(t, loki_first_solution_time(h, &seconds), ERR_NO_SOLUTION)
	testing.expect_value(t, loki_solution_count(h, &count), ERR_NO_SOLUTION)
}

// A limit that ends an optimization after its first solutions leaves the best
// one, not proven optimal, with a bound below it.
@(test)
capi_limit_keeps_best_solution :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	off := pigeons(h, 13, 12, true)
	defer delete(off)

	o := opt({max_work = 0.5})
	testing.expect_value(
		t,
		loki_minimize_opts(h, raw_data(off[:]), nil, i32(len(off)), nil, nil, 0, &o),
		SAT,
	)
	value, bound: i64
	testing.expect_value(t, loki_objective_value(h, &value), OK)
	testing.expect_value(t, loki_objective_bound(h, &bound), OK)
	testing.expect_value(t, loki_optimal(h), 0)
	testing.expectf(t, value >= 1, "cost %d is below the optimum 1", value)
	testing.expectf(t, bound < value, "bound %d isn't below cost %d", bound, value)
}
