#+private
package loki

import "core:testing"

// The hand trace from Lesson 14 part 2, step by step:
//   L: 2·a + 1·d <= 2      M: 3·y + 1·z <= 3
//   clauses (¬a ∨ y) and (¬a ∨ ¬y)
// Deciding a: propagate takes a's 2 off L (slack 0), so L forces ¬d. The
// clause (¬a ∨ y) puts y on the trail, and (¬a ∨ ¬y) is a conflict, all while
// propagate is still on a. So a was processed (before qhead), but ¬d and y were
// only queued: M never lost y's 3, and backtrack must not give it back.
@(test)
linear_backtrack_gives_back_only_processed_weights :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	d := new_bool_var(&m)
	y := new_bool_var(&m)
	z := new_bool_var(&m)
	add_linear(&m, {a, d}, {2, 1}, .Le, 2)
	add_linear(&m, {y, z}, {3, 1}, .Le, 3)
	add_clause(&m, lit_not(a), y)
	add_clause(&m, lit_not(a), lit_not(y))

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect_value(t, propagate(&s), NO_REASON) // nothing at the root
	testing.expect_value(t, s.slack[0], 2)
	testing.expect_value(t, s.slack[1], 3)

	new_decision_level(&s)
	assign(&s, a, NO_REASON)
	confl := propagate(&s)
	testing.expect(t, confl != NO_REASON && confl & LINEAR_BIT == 0) // a clause conflict
	testing.expect_value(t, len(s.trail), 3)
	testing.expect_value(t, s.trail[1], lit_not(d)) // forced by L
	testing.expect_value(t, s.reasons[lit_var(d)], Cref(0) | LINEAR_BIT)
	testing.expect_value(t, s.trail[2], y)
	testing.expect_value(t, s.qhead, 1) // only a was processed
	testing.expect_value(t, s.slack[0], 0) // a's 2 is gone
	testing.expect_value(t, s.slack[1], 3) // y is true, but its 3 was never taken

	backtrack(&s, 0)
	testing.expect_value(t, s.slack[0], 2) // a's 2 given back
	testing.expect_value(t, s.slack[1], 3) // and nothing given to M
}

// d's reason, as a clause: d's literal first, then ¬t for each true term
// before it on the trail.
@(test)
linear_reason_is_built_on_demand :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	c := new_bool_var(&m)
	d := new_bool_var(&m)
	add_linear(&m, {a, b, c, d}, {2, 2, 1, 1}, .Le, 3)

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	new_decision_level(&s)
	assign(&s, c, NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON) // slack 2: nothing forced
	new_decision_level(&s)
	assign(&s, a, NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON) // slack 0: b and d forced false

	testing.expect_value(t, s.trail[2], lit_not(b))
	testing.expect_value(t, s.trail[3], lit_not(d))
	r := reason_lits(&s, lit_var(b))
	testing.expect_value(t, len(r), 3)
	testing.expect_value(t, r[0], lit_not(b))
	testing.expect_value(t, r[1], lit_not(a))
	testing.expect_value(t, r[2], lit_not(c))
}

// 5·a + 1·b <= 3: a's term alone is over 3, so solver_make makes a false at
// level 0, before any search. (Search would find it too, with one conflict.)
@(test)
linear_heavy_term_is_false_before_search :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	a := new_bool_var(&m)
	b := new_bool_var(&m)
	add_linear(&m, {a, b}, {5, 1}, .Le, 3)

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	testing.expect_value(t, lit_value(&s, a), LBool.False)
	testing.expect_value(t, lit_value(&s, b), LBool.Undef)
	testing.expect_value(t, s.levels[lit_var(a)], 0)
}
