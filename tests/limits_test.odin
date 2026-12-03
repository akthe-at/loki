package tests

import loki ".."
import "base:intrinsics"
import "core:log"
import "core:testing"
import "core:thread"
import "core:time"

// Each test below also sets a second, looser limit as a backstop: if the limit
// under test were broken, the test fails in a few seconds instead of hanging.

// pigeonhole adds "n + 1 pigeons, n holes, at most one pigeon per hole" as
// clauses. It's Unsat, and clause learning needs exponentially many conflicts
// to prove it: for n = 10, far longer than any test should run.
pigeonhole :: proc(m: ^loki.Model, n: int) {
	p := make([][]loki.Literal, n + 1)
	defer {
		for row in p {
			delete(row)
		}
		delete(p)
	}
	for &row in p {
		row = make([]loki.Literal, n)
		for &l in row {
			l = loki.new_bool_var(m)
		}
		loki.add_clause(m, ..row) // every pigeon gets a hole
	}
	for h in 0 ..< n {
		for i in 0 ..< n + 1 {
			for j in i + 1 ..< n + 1 {
				loki.add_clause(m, loki.lit_not(p[i][h]), loki.lit_not(p[j][h]))
			}
		}
	}
}

@(test)
conflict_budget_stops_the_search :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	pigeonhole(&m, 10)
	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	s.max_conflicts = 1000
	s.time_limit = 5 * time.Second // backstop
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	testing.expect_value(t, s.conflicts, 1000)
	// the budget is per solve: a second call gets another 1000
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	testing.expect_value(t, s.conflicts, 2000)
}

@(test)
time_limit_stops_the_search :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	pigeonhole(&m, 10)
	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	s.time_limit = 50 * time.Millisecond
	s.max_conflicts = 20_000 // backstop: a few seconds, so past the 500 ms check
	start := time.tick_now()
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	took := time.tick_since(start)
	testing.expectf(t, took >= 50 * time.Millisecond, "stopped after %v, before the limit", took)
	testing.expectf(
		t,
		took < 500 * time.Millisecond,
		"stopped after %v, long past the limit",
		took,
	)
}

// Another thread sets the stop flag 30 ms in.
@(test)
stop_flag_stops_the_search :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	pigeonhole(&m, 10)
	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	stop := false
	s.stop = &stop
	s.max_conflicts = 20_000 // backstop

	stopper := thread.create_and_start_with_data(&stop, proc(data: rawptr) {
		time.sleep(30 * time.Millisecond)
		intrinsics.atomic_store((^bool)(data), true)
	})
	defer thread.destroy(stopper)
	start := time.tick_now()
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	took := time.tick_since(start)
	thread.join(stopper)
	testing.expectf(t, took < 500 * time.Millisecond, "stopped after %v", took)

	// still set: the next solve stops before any conflict
	before := s.conflicts
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	testing.expect_value(t, s.conflicts, before)
}

// After a limit, the solver is fine: lift it and the same solver finishes,
// keeping what it learned. 6 pigeons in 5 holes is small enough to prove.
@(test)
solver_works_after_a_limit :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	pigeonhole(&m, 5)
	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	s.max_conflicts = 10
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	learned := len(s.learnts)
	testing.expect(t, learned > 0, "nothing learned in 10 conflicts")
	s.max_conflicts = 0
	testing.expect_value(t, loki.solve(&s), loki.Result.Unsat)

	// and with assumptions: Unknown leaves no blame behind
	m2: loki.Model
	defer loki.model_destroy(&m2)
	pigeonhole(&m2, 10)
	extra := loki.new_bool_var(&m2)
	s2 := loki.solver_make(&m2.formula)
	defer loki.solver_destroy(&s2)
	s2.max_conflicts = 100
	s2.time_limit = 5 * time.Second // backstop
	assume := [1]loki.Literal{extra}
	testing.expect_value(t, loki.solve_with_assumptions(&s2, assume[:]), loki.Result.Unknown)
	testing.expect_value(t, s2.conflicts, 100)
	testing.expect_value(t, len(s2.failed_assumptions), 0)
}

// A deterministic-time budget stops the search once that much work is done,
// and each solve call gets its own.
@(test)
deterministic_limit_stops_the_search :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	pigeonhole(&m, 10)
	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	s.max_deterministic_time = 0.02
	s.max_conflicts = 20_000 // backstop
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	first := loki.deterministic_time(&s)
	testing.expectf(t, 0.02 <= first && first < 0.025, "stopped at %v", first)
	testing.expect(t, s.conflicts < 20_000)
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	second := loki.deterministic_time(&s) - first
	testing.expectf(
		t,
		0.02 <= second && second < 0.025,
		"second call stopped after %v more",
		second,
	)
}

// pigeonhole_as_sums is the pigeonhole problem written as sums: each pigeon
// takes at least one hole, and no two pigeons share one, pair by pair. Half a
// pigeon in every pair fits, so the LP (at level 2, 561 rows for n = 10)
// never proves anything, and costs real work at every node.
pigeonhole_as_sums :: proc(m: ^loki.Model, n: int) {
	p := make([][]loki.Literal, n + 1)
	defer {
		for row in p {
			delete(row)
		}
		delete(p)
	}
	for &row in p {
		row = make([]loki.Literal, n)
		for &l in row {
			l = loki.new_bool_var(m)
		}
		loki.add_linear(m, row, nil, .Ge, 1)
	}
	for h in 0 ..< n {
		for i in 0 ..< n + 1 {
			for j in i + 1 ..< n + 1 {
				loki.add_linear(m, {p[i][h], p[j][h]}, nil, .Le, 1)
			}
		}
	}
}

// With the LP on, a search under a deterministic budget is the same search
// every time, and the LP keeps to its share of the work.
@(test)
deterministic_search_repeats :: proc(t: ^testing.T) {
	Run :: struct {
		result:           loki.Result,
		conflicts, calls: int,
		search, lp:       int,
	}
	run :: proc() -> Run {
		m: loki.Model
		defer loki.model_destroy(&m)
		pigeonhole_as_sums(&m, 10)
		s := loki.solver_make(&m.formula)
		defer loki.solver_destroy(&s)
		s.linearization_level = 2
		s.max_deterministic_time = 0.3
		s.time_limit = 5 * time.Second // backstop
		r := loki.solve(&s)
		return {r, s.conflicts, s.lp_calls, s.search_work, s.lp.work}
	}
	a := run()
	b := run()
	testing.expect_value(t, a.result, loki.Result.Unknown)
	testing.expectf(t, a == b, "two runs differ: %v and %v", a, b)
	testing.expectf(t, a.calls > 10, "only %d LP calls", a.calls)

	lp := f64(a.lp) * loki.LP_WORK_SECONDS
	total := lp + f64(a.search) * loki.SEARCH_WORK_SECONDS
	testing.expectf(t, lp <= 0.3 * total + 0.03, "the LP took %v of %v", lp, total)
	testing.expectf(t, lp >= 0.2 * total, "the LP took only %v of %v", lp, total)
	testing.expectf(t, 0.3 <= total && total < 0.35, "stopped at %v", total)
}

// A short solve gets its LP: until the LP has used LP_GRACE, it isn't held to
// its share, so in the first 0.01 it may take most of the work.
@(test)
lp_grace_covers_a_short_solve :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	pigeonhole_as_sums(&m, 10)
	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	s.linearization_level = 2
	s.max_deterministic_time = 0.01
	s.time_limit = 5 * time.Second // backstop
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	lp := f64(s.lp.work) * loki.LP_WORK_SECONDS
	total := loki.deterministic_time(&s)
	testing.expectf(t, lp > 0.5 * total, "the LP took %v of %v", lp, total)
}

// x < y and y < x over 0..20,000 is Unsat, but the bounds only find out a
// step at a time: one propagation pass of about 40,000 bound changes. The
// limits still stop it within a few thousand of them, not at its end.
@(test)
limits_stop_a_long_propagation :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second)
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 20_000)
	y := loki.new_int_var(&m, 0, 20_000)
	loki.add_int_linear(&m, {x, y}, {1, -1}, .Le, -1)
	loki.add_int_linear(&m, {y, x}, {1, -1}, .Le, -1)

	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	s.linearization_level = 0
	s.max_deterministic_time = 0.00001
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	d := loki.deterministic_time(&s)
	testing.expectf(t, d < 0.0002, "stopped at %v", d)

	// the stop flag too
	s2 := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s2)
	s2.linearization_level = 0
	stop := false
	s2.stop = &stop
	s2.max_conflicts = 1 // nothing else stops it before the flag
	work_before := loki.deterministic_time(&s2)
	stop = true
	testing.expect_value(t, loki.solve(&s2), loki.Result.Unknown)
	testing.expectf(t, loki.deterministic_time(&s2) == work_before, "worked after the stop")

	// and without limits it finishes the pass: Unsat
	s3 := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s3)
	s3.linearization_level = 0
	testing.expect_value(t, loki.solve(&s3), loki.Result.Unsat)
	testing.expectf(
		t,
		loki.deterministic_time(&s3) > 0.0005,
		"the pass took only %v",
		loki.deterministic_time(&s3),
	)
}

// The stop flag in the middle of one long propagation pass: x < y and y < x
// over 0..60,000, about 120,000 bound changes in a single pass, stopped by
// another thread 20 ms in.
@(test)
stop_flag_stops_a_long_propagation :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second)
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 60_000)
	y := loki.new_int_var(&m, 0, 60_000)
	loki.add_int_linear(&m, {x, y}, {1, -1}, .Le, -1)
	loki.add_int_linear(&m, {y, x}, {1, -1}, .Le, -1)

	// First how long the whole pass takes, to know the stop came early.
	whole: time.Duration
	{
		s := loki.solver_make(&m.formula)
		defer loki.solver_destroy(&s)
		s.linearization_level = 0
		start := time.tick_now()
		testing.expect_value(t, loki.solve(&s), loki.Result.Unsat)
		whole = time.tick_since(start)
	}
	if whole < 200 * time.Millisecond {
		log.infof("the pass took %v: too fast for this test to tell", whole)
		return
	}

	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	s.linearization_level = 0
	stop := false
	s.stop = &stop
	stopper := thread.create_and_start_with_data(&stop, proc(data: rawptr) {
		time.sleep(20 * time.Millisecond)
		intrinsics.atomic_store((^bool)(data), true)
	})
	defer thread.destroy(stopper)
	start := time.tick_now()
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	took := time.tick_since(start)
	thread.join(stopper)
	testing.expectf(t, took < whole / 2, "stopped after %v of a %v pass", took, whole)
}

// Few literals with long watch lists: 100 literals forced in a chain, each
// watched by 1,000 satisfied clauses, about 100,000 units of work in a pass
// of only 101 literals. The limit is checked by work done, not by literals
// taken off the trail, so it stops the pass within one watch list.
@(test)
limits_stop_a_pass_of_few_literals :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second)
	m: loki.Model
	defer loki.model_destroy(&m)
	top := loki.new_bool_var(&m)
	loki.add_clause(&m, top)
	x: [100]loki.Literal
	for &l in x {
		l = loki.new_bool_var(&m)
	}
	loki.add_clause(&m, x[0])
	for i in 0 ..< len(x) {
		if i + 1 < len(x) {
			loki.add_clause(&m, loki.lit_not(x[i]), x[i + 1])
		}
		for _ in 0 ..< 1000 {
			loki.add_clause(&m, loki.lit_not(x[i]), top)
		}
	}

	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	s.max_deterministic_time = 0.00001
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	d := loki.deterministic_time(&s)
	testing.expectf(t, d < 0.00005, "stopped at %v", d)

	// and without a limit the pass does all that work: Sat
	s2 := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s2)
	testing.expect_value(t, loki.solve(&s2), loki.Result.Sat)
	d2 := loki.deterministic_time(&s2)
	testing.expectf(t, d2 > 0.0005, "the pass took only %v", d2)
}

// One long LP solve: 300 sums over 0..10 that the lower bounds break, about
// 300 pivots of 300 x 300 at the root. The limits reach inside the simplex,
// so a small budget stops it within a pivot or two.
@(test)
limits_stop_a_long_lp_solve :: proc(t: ^testing.T) {
	testing.set_fail_timeout(t, 30 * time.Second)
	m: loki.Model
	defer loki.model_destroy(&m)
	N :: 300
	x: [N]loki.Int_Var
	for &v in x {
		v = loki.new_int_var(&m, 0, 10)
	}
	for i in 0 ..< N {
		vars: [10]loki.Int_Var
		for j in 0 ..< 10 {
			vars[j] = x[(i * 7 + j * 31) % N]
		}
		loki.add_int_linear(&m, vars[:], nil, .Ge, 30)
	}

	s := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s)
	s.linearization_level = 1
	s.max_deterministic_time = 0.00002
	testing.expect_value(t, loki.solve(&s), loki.Result.Unknown)
	d := loki.deterministic_time(&s)
	testing.expectf(t, d < 0.0001, "stopped at %v", d)

	// unstopped, the first LP solve alone is far more work than that
	s2 := loki.solver_make(&m.formula)
	defer loki.solver_destroy(&s2)
	s2.linearization_level = 1
	s2.max_conflicts = 1
	loki.solve(&s2)
	d2 := loki.deterministic_time(&s2)
	testing.expectf(t, d2 > 0.0005, "the solve took only %v", d2)
}
