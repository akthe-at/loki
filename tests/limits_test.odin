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

