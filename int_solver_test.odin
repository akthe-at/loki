#+private
package loki

import "core:slice"
import "core:testing"

// A true bound literal makes every bound literal below it true, a false one
// makes every one above it false, each through its neighbour, and a clause on
// one of them hears about it. Backtracking undoes all of it.
@(test)
int_bound_literals_imply_their_neighbours :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 9)
	ge3 := int_ge(&m, x, 3)
	ge5 := int_ge(&m, x, 5)
	ge7 := int_ge(&m, x, 7)
	b := new_bool_var(&m)
	add_clause(&m, lit_not(ge5), b) // [x >= 5] -> b

	s := solver_make(&m.formula)
	defer solver_destroy(&s)

	new_decision_level(&s)
	assign(&s, ge7, NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON)
	testing.expect_value(t, lit_value(&s, ge5), LBool.True)
	testing.expect_value(t, lit_value(&s, ge3), LBool.True)
	testing.expect_value(t, lit_value(&s, b), LBool.True)
	testing.expect_value(t, s.int_lb[x], 7)
	testing.expect_value(t, s.reasons[lit_var(ge5)], CHAIN_REASON)
	testing.expect(t, slice.equal(reason_lits(&s, lit_var(ge3)), []Literal{ge3, lit_not(ge5)}))

	backtrack(&s, 0)
	testing.expect_value(t, s.int_lb[x], 0)
	testing.expect_value(t, len(s.int_trail), 0)
	testing.expect_value(t, lit_value(&s, ge5), LBool.Undef)

	new_decision_level(&s)
	assign(&s, lit_not(ge3), NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON)
	testing.expect_value(t, lit_value(&s, ge5), LBool.False)
	testing.expect_value(t, lit_value(&s, ge7), LBool.False)
	testing.expect_value(t, s.int_ub[x], 2)
	testing.expect(t, slice.equal(reason_lits(&s, lit_var(ge7)), []Literal{lit_not(ge7), ge5}))

	backtrack(&s, 0)
	testing.expect_value(t, s.int_ub[x], 9)
}

// x + y <= 10 over 0..9: y >= 7 caps x at 3, through a bound literal the
// solver makes itself, explained by y's bound alone. Backtracking gives the
// constraint's minimum activity back.
@(test)
int_linear_tightens_a_bound_and_explains_it :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x := new_int_var(&m, 0, 9)
	y := new_int_var(&m, 0, 9)
	add_int_linear(&m, {x, y}, nil, .Le, 10)
	y7 := int_ge(&m, y, 7)

	s := solver_make(&m.formula)
	defer solver_destroy(&s)
	n := len(s.values)
	testing.expect_value(t, s.int_minact[0], 0)

	new_decision_level(&s)
	assign(&s, y7, NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON)
	testing.expect_value(t, s.int_minact[0], 7)
	testing.expect_value(t, s.int_ub[x], 3)
	testing.expect_value(t, len(s.values), n + 1) // [x >= 4], made during the search
	x4 := s.int_enc[x][0].lit
	testing.expect_value(t, s.int_enc[x][0].value, 4)
	testing.expect_value(t, lit_value(&s, x4), LBool.False)
	testing.expect(
		t,
		slice.equal(reason_lits(&s, lit_var(x4)), []Literal{lit_not(x4), lit_not(y7)}),
	)

	backtrack(&s, 0)
	testing.expect_value(t, s.int_minact[0], 0)
	testing.expect_value(t, s.int_ub[x], 9)
	testing.expect_value(t, lit_value(&s, x4), LBool.Undef)

	// the literal stays, and works the next time
	new_decision_level(&s)
	assign(&s, x4, NO_REASON)
	testing.expect_value(t, propagate(&s), NO_REASON)
	testing.expect_value(t, s.int_lb[x], 4)
	testing.expect_value(t, s.int_ub[y], 6)
}
