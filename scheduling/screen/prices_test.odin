package roster_screen

import "core:testing"

@(test)
integer_certificate :: proc(t: ^testing.T) {
	// Two possible transfers of job 0 share a budget with job 1.
	// The best choice earns 3. Arbitrary prices must never cut it off.
	p := Problem {
		n = 3,
	}
	p.moves[0] = {0, 0, 1, 2}
	p.moves[1] = {0, 0, 2, 3}
	p.moves[2] = {1, 1, 0, 1}
	row := Row {
		b = 2,
	}
	row.a[0], row.a[1], row.a[2] = 1, 2, 1
	add(&p, row)
	row.b, row.a[1], row.a[2] = 1, 1, 0
	add(&p, row)
	y: [MAX_ROWS]int
	testing.expect_value(t, certify(&p, y), 4)
	for price in ([6]int{1, SCALE / 2, SCALE - 1, SCALE, SCALE + 1, 9999 * SCALE}) {
		y[0] = price
		testing.expect(t, certify(&p, y) >= 3)
	}
	y[0] = SCALE
	testing.expect_value(t, certify(&p, y), 3)
	testing.expect_value(t, certify(&p, prices(&p)), 3)
}

@(test)
fractional_gain :: proc(t: ^testing.T) {
	// Moving one shift would add two hours above a single hour of slack.
	p := Problem {
		n = 1,
	}
	p.moves[0] = {0, 0, 1, 1}
	row := Row {
		b = 1,
	}
	row.a[0] = 2
	add(&p, row)
	testing.expect_value(t, certify(&p, prices(&p)), 0)
}

@(test)
candidate_is_a_suggestion :: proc(t: ^testing.T) {
	// A two-thirds transfer rounds up, even though it cannot fit.
	p := Problem {
		n = 1,
	}
	p.moves[0] = {31, 0, 3, 3}
	row := Row {
		b = 2,
	}
	row.a[0] = 3
	add(&p, row)
	candidate: Candidate
	y := prices(&p, nil, &candidate)
	testing.expect_value(t, candidate.to[31], 4)
	testing.expect_value(t, candidate.rounded, 1)
	testing.expect_value(t, certify(&p, y), 2)
	// A new dictionary must not inherit any of the previous suggestion.
	p.moves[0].gain = -1
	y = prices(&p, nil, &candidate)
	testing.expect_value(t, candidate.to[31], 0)
	testing.expect_value(t, candidate.rounded, 0)
	testing.expect_value(t, certify(&p, y), 0)
}
