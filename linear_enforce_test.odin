#+private
package loki

import "core:testing"

// enforcement_status on each of its four answers.
@(test)
enforcement_status_cases :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	e1 := new_bool_var(&m)
	e2 := new_bool_var(&m)
	e3 := new_bool_var(&m)

	s := solver_make(&m.formula)
	defer solver_destroy(&s)

	status, open := enforcement_status(&s, nil)
	testing.expect_value(t, status, Enforcement.On) // no literals: always on
	status, open = enforcement_status(&s, {e1, e2})
	testing.expect_value(t, status, Enforcement.Open)

	new_decision_level(&s)
	assign(&s, e1, NO_REASON)
	status, open = enforcement_status(&s, {e1, e2})
	testing.expect_value(t, status, Enforcement.Last_Open)
	testing.expect_value(t, open, e2)
	status, open = enforcement_status(&s, {e1})
	testing.expect_value(t, status, Enforcement.On)

	assign(&s, lit_not(e3), NO_REASON)
	status, open = enforcement_status(&s, {e2, e3, e1})
	testing.expect_value(t, status, Enforcement.Off) // a false one wins, wherever it is
}

// "0 >= 1, but only if e" can never hold, so e must be false. Nothing on the
// trail would ever make propagate look at it: solver_make has to.
@(test)
enforced_impossible_switches_off_at_the_root :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	e := new_bool_var(&m)
	add_linear(&m, {}, nil, .Ge, 1, {e}) // stored as: (no terms) <= -1, if e

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect(t, !s.proven_unsat)
	testing.expect_value(t, lit_value(&s, e), LBool.False)
	testing.expect_value(t, s.levels[lit_var(e)], 0)
}

// With two guards, the root can't decide which one to switch off. Once e1 is
// true, e2 is the last one open, and it's forced false, because of e1.
@(test)
two_guards_wait_for_each_other :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	e1 := new_bool_var(&m)
	e2 := new_bool_var(&m)
	add_linear(&m, {}, nil, .Ge, 1, {e1, e2})

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect(t, !s.proven_unsat)
	testing.expect_value(t, lit_value(&s, e1), LBool.Undef)
	testing.expect_value(t, lit_value(&s, e2), LBool.Undef)

	new_decision_level(&s)
	assign(&s, e1, NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON)
	testing.expect_value(t, lit_value(&s, e2), LBool.False)
	r := reason_lits(&s, lit_var(e2))
	testing.expect_value(t, len(r), 2)
	testing.expect_value(t, r[0], lit_not(e2))
	testing.expect_value(t, r[1], lit_not(e1))
}

// e → 5·a + 1·b <= 3: a is too heavy, but only while e is true. So a stays open
// at the root, and is forced false once e is decided, with e in its reason.
@(test)
enforced_heavy_term_waits_for_its_guard :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	e := new_bool_var(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	add_linear(&m, {a, b}, {5, 1}, .Le, 3, {e})

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect_value(t, lit_value(&s, a), LBool.Undef)

	new_decision_level(&s)
	assign(&s, e, NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON)
	testing.expect_value(t, lit_value(&s, a), LBool.False)
	testing.expect_value(t, lit_value(&s, b), LBool.Undef)
	r := reason_lits(&s, lit_var(a))
	testing.expect_value(t, len(r), 2)
	testing.expect_value(t, r[0], lit_not(a))
	testing.expect_value(t, r[1], lit_not(e))
}

// The checker looks at the clause alone. e → a + b <= 1 implies (¬e ∨ ¬a ∨ ¬b).
// Drop the guard and it doesn't: e false, a and b true breaks the clause but
// not the constraint. Drop a needed term and it doesn't either.
@(test)
checker_rejects_what_does_not_follow :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	e := new_bool_var(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	add_linear(&m, {a, b}, nil, .Le, 1, {e})
	c := m.formula.linears[0]

	testing.expect(t, explanation_implied(c, {lit_not(e), lit_not(a), lit_not(b)}))
	testing.expect(t, explanation_implied(c, {lit_not(b), lit_not(e), lit_not(a)})) // order doesn't matter
	testing.expect(t, !explanation_implied(c, {lit_not(a), lit_not(b)})) // guard dropped
	testing.expect(t, !explanation_implied(c, {lit_not(e), lit_not(a)})) // b dropped: a alone fits
	testing.expect(t, !explanation_implied(c, {lit_not(e), a, lit_not(b)})) // a false, not true
}
