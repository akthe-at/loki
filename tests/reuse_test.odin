package tests

import loki ".."
import "core:testing"


// make_solver parses text into a heap-allocated formula (the solver keeps a
// pointer to it) and builds a solver for it. Free both with destroy.
make_solver :: proc(t: ^testing.T, text: string) -> (f: ^loki.Formula, s: loki.Solver) {
	f = new(loki.Formula)
	err: loki.Parse_Error
	f^, err = loki.parse_dimacs_string(text)
	testing.expect_value(t, err, loki.Parse_Error.None)
	s = loki.solver_make(f)
	return
}

destroy :: proc(f: ^loki.Formula, s: ^loki.Solver) {
	loki.solver_destroy(s)
	loki.formula_destroy(f)
	free(f)
}

// A formula that is Unsat by itself stays Unsat on every later solve.
@(test)
unsat_stays_unsat :: proc(t: ^testing.T) {
	text := pigeonhole_dimacs(3, 2)
	defer delete(text)
	f, s := make_solver(t, text)
	defer destroy(f, &s)

	testing.expect_value(t, loki.solve(&s), loki.Result.Unsat)
	testing.expect_value(t, loki.solve(&s), loki.Result.Unsat)
}

// An empty clause or two clashing units make the formula Unsat before any search.
@(test)
unsat_from_units :: proc(t: ^testing.T) {
	for text in ([]string{"p cnf 1 1\n0\n", "p cnf 2 3\n1 0\n2 0\n-1 0\n"}) {
		f, s := make_solver(t, text)
		defer destroy(f, &s)
		testing.expect_value(t, loki.solve(&s), loki.Result.Unsat)
		testing.expect_value(t, loki.solve(&s), loki.Result.Unsat)
	}
}

// Solving a Sat formula again gives Sat again, with a valid model each time.
@(test)
solve_again_after_sat :: proc(t: ^testing.T) {
	text := pigeonhole_dimacs(6, 6)
	defer delete(text)
	f, s := make_solver(t, text)
	defer destroy(f, &s)

	for round in 0 ..< 3 {
		testing.expect_value(t, loki.solve(&s), loki.Result.Sat)
		solution := make([]bool, f.num_vars)
		defer delete(solution)
		for v, i in s.values {
			solution[i] = v == .True
		}
		for c, ci in f.clauses {
			testing.expectf(
				t,
				loki.clause_satisfied(c, solution),
				"round %d: model breaks clause %d",
				round,
				ci,
			)
		}
	}
}

// A second solve starts its own reduction schedule: it must not reduce at
// once just because the first solve already had many conflicts.
@(test)
second_solve_does_not_reduce_at_once :: proc(t: ^testing.T) {
	text := pigeonhole_dimacs(7, 7)
	defer delete(text)
	f, s := make_solver(t, text)
	defer destroy(f, &s)
	s.reduce_first = 20
	s.reduce_inc = 10

	testing.expect_value(t, loki.solve(&s), loki.Result.Sat)
	testing.expect(
		t,
		s.conflicts > 2 * s.reduce_first,
		"the first solve needs enough conflicts for this test",
	)
	conflicts, reductions := s.conflicts, s.reductions

	testing.expect_value(t, loki.solve(&s), loki.Result.Sat)
	if s.conflicts - conflicts < s.reduce_first {
		testing.expect_value(t, s.reductions, reductions)
	}
}
