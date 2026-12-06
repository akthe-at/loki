package capi

import loki ".."
import "core:math/rand"
import "core:mem"
import "core:testing"

// begin_tracking makes this thread's exported procs allocate through a
// tracking allocator; end_tracking checks that everything was freed.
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

@(private = "file")
lits_of :: proc(lits: []i32) -> [^]i32 {
	return raw_data(lits)
}

@(private = "file")
error_of :: proc(h: ^Handle) -> string {
	return string(loki_last_error(h))
}

@(test)
capi_records_error_messages :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	testing.expect_value(t, error_of(h), "")
	a := loki_new_bool(h)
	_ = loki_new_bool(h)

	bad := []i32{a, 7}
	testing.expect_value(t, loki_add_clause(h, lits_of(bad), 2), ERR_LITERAL)
	testing.expect_value(
		t,
		error_of(h),
		"loki_add_clause: no literal 7 in a model with 2 variables",
	)

	// A call that succeeds clears the message.
	ok := []i32{a}
	testing.expect_value(t, loki_add_clause(h, lits_of(ok), 1), OK)
	testing.expect_value(t, error_of(h), "")

	testing.expect_value(t, loki_add_at_most_one(h, lits_of(ok), -2), ERR_COUNT)
	testing.expect_value(t, error_of(h), "loki_add_at_most_one: negative length -2")
	testing.expect_value(t, loki_add_exactly_one(h, nil, 1), ERR_NULL)
	testing.expect_value(t, error_of(h), "loki_add_exactly_one: lits is NULL")
	testing.expect_value(t, loki_value(h, a), ERR_NO_SOLUTION)
	testing.expect_value(t, error_of(h), "loki_value: no solution to read")
	testing.expect_value(t, loki_add_linear(h, lits_of(ok), nil, 1, 0, 1), ERR_ARGUMENT)
	testing.expect_value(
		t,
		error_of(h),
		"loki_add_linear: op 0 is not LOKI_LE, LOKI_GE or LOKI_EQ",
	)
	testing.expect_value(t, loki_new_int(h, 3, 2), ERR_ARGUMENT)
	testing.expect_value(t, error_of(h), "loki_new_int: empty domain 3..2")
	lit: i32
	testing.expect_value(t, loki_int_ge(h, 0, 1, &lit), ERR_INT_VAR)
	testing.expect_value(t, error_of(h), "loki_int_ge: no integer variable 0 in a model with 0")

	// A NULL model has nowhere to keep a message, so it gets a fixed one.
	testing.expect_value(t, string(loki_last_error(nil)), "loki_last_error: the model is NULL")
}

@(test)
capi_cuts_long_messages_short :: proc(t: ^testing.T) {
	h := new(Handle)
	defer free(h)
	long: [400]u8
	for &c in long {
		c = 'x'
	}
	testing.expect_value(t, fail(h, ERR_ARGUMENT, "p", "%s", string(long[:])), ERR_ARGUMENT)
	msg := error_of(h)
	testing.expect_value(t, len(msg), ERROR_SIZE - 1)
	testing.expect_value(t, msg[:3], "p: ")
}

@(test)
capi_at_most_one_and_exactly_one :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	// 12 literals: above the pairwise limit, so the counter is used too.
	for n in ([]int{3, 12}) {
		h := loki_model_new()
		defer loki_model_free(h)
		lits := make([]i32, n)
		defer delete(lits)
		for &l in lits {
			l = loki_new_bool(h)
		}
		testing.expect_value(t, loki_add_exactly_one(h, lits_of(lits), i32(n)), OK)
		testing.expect_value(t, loki_solve(h), SAT)
		trues := 0
		for l in lits {
			trues += int(loki_value(h, l))
		}
		testing.expect_value(t, trues, 1)

		// Two forced true breaks at most one.
		testing.expect_value(t, loki_add_at_most_one(h, lits_of(lits), i32(n)), OK)
		testing.expect_value(t, loki_add_clause(h, lits_of(lits[0:1]), 1), OK)
		testing.expect_value(t, loki_add_clause(h, lits_of(lits[n - 1:n]), 1), OK)
		testing.expect_value(t, loki_solve(h), UNSAT)
	}

	// exactly one of nothing can't hold.
	h := loki_model_new()
	defer loki_model_free(h)
	testing.expect_value(t, loki_add_exactly_one(h, nil, 0), OK)
	testing.expect_value(t, loki_solve(h), UNSAT)
}

@(test)
capi_linear_sums :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	// 3a + 2b + 2c with each op, checked against every assignment.
	Case :: struct {
		op: i32,
		k:  i64,
	}
	for c in ([]Case{{LE, 3}, {GE, 4}, {EQ, 4}, {EQ, 6}, {GE, 8}}) {
		for forced in 0 ..< 8 {
			h := loki_model_new()
			defer loki_model_free(h)
			lits := []i32{loki_new_bool(h), loki_new_bool(h), loki_new_bool(h)}
			weights := []i64{3, 2, 2}
			testing.expect_value(
				t,
				loki_add_linear(h, lits_of(lits), raw_data(weights), 3, c.op, c.k),
				OK,
			)
			sum: i64
			for l, i in lits {
				on := forced & (1 << uint(i)) != 0
				unit := []i32{l if on else -l}
				loki_add_clause(h, lits_of(unit), 1)
				if on {
					sum += weights[i]
				}
			}
			holds := sum <= c.k if c.op == LE else sum >= c.k if c.op == GE else sum == c.k
			testing.expectf(
				t,
				loki_solve(h) == (SAT if holds else UNSAT),
				"op %d k %d assignment %d",
				c.op,
				c.k,
				forced,
			)
		}
	}

	// weights NULL means 1 each: at least 2 of 3.
	h := loki_model_new()
	defer loki_model_free(h)
	lits := []i32{loki_new_bool(h), loki_new_bool(h), loki_new_bool(h)}
	testing.expect_value(t, loki_add_linear(h, lits_of(lits), nil, 3, GE, 2), OK)
	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect(
		t,
		loki_value(h, lits[0]) + loki_value(h, lits[1]) + loki_value(h, lits[2]) >= 2,
	)

	// Refused sums add nothing.
	before := len(h.model.formula.linears)
	big := []i64{max(i64), 1, 1}
	tiny := []i64{min(i64), 1, 1}
	testing.expect_value(
		t,
		loki_add_linear(h, lits_of(lits), raw_data(big), 3, LE, 1),
		ERR_OVERFLOW,
	)
	testing.expect_value(
		t,
		loki_add_linear(h, lits_of(lits), raw_data(tiny), 3, LE, 1),
		ERR_OVERFLOW,
	)
	testing.expect_value(t, loki_add_linear(h, lits_of(lits), nil, 3, LE, min(i64)), ERR_OVERFLOW)
	testing.expect_value(t, loki_add_linear(h, lits_of(lits), nil, 3, 4, 1), ERR_ARGUMENT)
	testing.expect_value(t, loki_add_linear(h, lits_of(lits), nil, -1, LE, 1), ERR_COUNT)
	bad := []i32{lits[0], 9}
	testing.expect_value(t, loki_add_linear(h, lits_of(bad), nil, 2, LE, 1), ERR_LITERAL)
	testing.expect_value(t, len(h.model.formula.linears), before)
}

@(test)
capi_integer_variables :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	x := loki_new_int(h, 0, 10)
	y := loki_new_int(h, -5, 5)
	testing.expect_value(t, x, 0)
	testing.expect_value(t, y, 1)

	testing.expect_value(t, loki_new_int(h, 3, 2), ERR_ARGUMENT)
	testing.expect_value(t, loki_new_int(h, 0, i64(loki.SUM_LIMIT) + 1), ERR_OVERFLOW)
	testing.expect_value(t, loki_new_int(h, -i64(loki.SUM_LIMIT) - 1, 0), ERR_OVERFLOW)
	testing.expect_value(t, loki_new_int(h, -i64(loki.SUM_LIMIT), i64(loki.SUM_LIMIT)), 2)

	// x >= 7, x <= 8, and y == -2.
	ge, le, eq: i32
	testing.expect_value(t, loki_int_ge(h, x, 7, &ge), OK)
	testing.expect_value(t, loki_int_le(h, x, 8, &le), OK)
	testing.expect_value(t, loki_int_eq(h, y, -2, &eq), OK)
	testing.expect(t, le < 0) // [x <= 8] is the negation of [x >= 9]
	for l in ([]i32{ge, le, eq}) {
		unit := []i32{l}
		testing.expect_value(t, loki_add_clause(h, lits_of(unit), 1), OK)
	}
	testing.expect_value(t, loki_solve(h), SAT)
	xv, yv: i64
	testing.expect_value(t, loki_int_value(h, x, &xv), OK)
	testing.expect_value(t, loki_int_value(h, y, &yv), OK)
	testing.expect(t, xv == 7 || xv == 8)
	testing.expect_value(t, yv, -2)
	testing.expect_value(t, loki_value(h, le), 1)

	// Above the largest value, [x >= v] is always false: a negative literal.
	never: i32
	testing.expect_value(t, loki_int_ge(h, x, 11, &never), OK)
	testing.expect(t, never < 0)
	testing.expect_value(t, loki_value(h, never), ERR_NO_SOLUTION) // asking for a literal drops the solution
	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect_value(t, loki_value(h, never), 0)

	// Bad arguments.
	testing.expect_value(t, loki_int_ge(h, x, 1, nil), ERR_NULL)
	testing.expect_value(t, loki_int_le(h, 3, 1, &ge), ERR_INT_VAR)
	testing.expect_value(t, loki_int_eq(h, -1, 1, &ge), ERR_INT_VAR)
	testing.expect_value(t, loki_int_value(h, x, nil), ERR_NULL)
	testing.expect_value(t, loki_int_value(h, 7, &xv), ERR_INT_VAR)
	testing.expect_value(t, loki_int_value(h, min(i32), &xv), ERR_INT_VAR)
	_ = loki_new_bool(h)
	testing.expect_value(t, loki_int_value(h, x, &xv), ERR_NO_SOLUTION)
}

@(test)
capi_integer_sums :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	x := loki_new_int(h, 0, 10)
	y := loki_new_int(h, 0, 10)
	vars := []i32{x, y}
	coefs := []i64{3, 2}
	testing.expect_value(t, loki_add_int_linear(h, raw_data(vars), raw_data(coefs), 2, EQ, 12), OK)
	testing.expect_value(t, loki_add_int_linear(h, raw_data(vars), nil, 2, GE, 5), OK) // x + y >= 5
	testing.expect_value(t, loki_solve(h), SAT)
	xv, yv: i64
	loki_int_value(h, x, &xv)
	loki_int_value(h, y, &yv)
	testing.expect_value(t, 3 * xv + 2 * yv, 12)
	testing.expect(t, xv + yv >= 5)

	before := len(h.model.formula.int_linears)
	huge := []i64{i64(loki.SUM_LIMIT), 1}
	testing.expect_value(
		t,
		loki_add_int_linear(h, raw_data(vars), raw_data(huge), 2, LE, 0),
		ERR_OVERFLOW,
	)
	testing.expect_value(t, loki_add_int_linear(h, raw_data(vars), nil, 2, 7, 0), ERR_ARGUMENT)
	testing.expect_value(t, loki_add_int_linear(h, nil, nil, 2, LE, 0), ERR_NULL)
	testing.expect_value(t, loki_add_int_linear(h, raw_data(vars), nil, -2, LE, 0), ERR_COUNT)
	bad := []i32{x, 2}
	testing.expect_value(t, loki_add_int_linear(h, raw_data(bad), nil, 2, LE, 0), ERR_INT_VAR)
	testing.expect_value(t, len(h.model.formula.int_linears), before)
	testing.expect_value(t, loki_solve(h), SAT) // nothing refused got in
}

@(test)
capi_minimize_and_maximize :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	x := loki_new_int(h, 0, 5)
	y := loki_new_int(h, 0, 5)
	vars := []i32{x, y}
	testing.expect_value(t, loki_add_int_linear(h, raw_data(vars), nil, 2, GE, 4), OK) // x + y >= 4

	value: i64
	testing.expect_value(t, loki_objective_value(h, &value), ERR_NO_SOLUTION)

	// minimize 3x + 2y: x = 0, y = 4, cost 8.
	coefs := []i64{3, 2}
	testing.expect_value(t, loki_minimize(h, nil, nil, 0, raw_data(vars), raw_data(coefs), 2), SAT)
	testing.expect_value(t, loki_objective_value(h, &value), OK)
	testing.expect_value(t, value, 8)
	xv, yv: i64
	loki_int_value(h, x, &xv)
	loki_int_value(h, y, &yv)
	testing.expect_value(t, xv, 0)
	testing.expect_value(t, yv, 4)

	// maximize 4a - 3b + x with a Boolean a, b: a, not b, x = 5 -> 9.
	a := loki_new_bool(h)
	b := loki_new_bool(h)
	lits := []i32{a, b}
	weights := []i64{4, -3}
	testing.expect_value(
		t,
		loki_maximize(h, raw_data(lits), raw_data(weights), 2, raw_data(vars), nil, 1),
		SAT,
	)
	testing.expect_value(t, loki_objective_value(h, &value), OK)
	testing.expect_value(t, value, 9)
	testing.expect_value(t, loki_value(h, a), 1)
	testing.expect_value(t, loki_value(h, b), 0)

	// A plain solve has no objective.
	testing.expect_value(t, loki_solve(h), SAT)
	testing.expect_value(t, loki_objective_value(h, &value), ERR_NO_SOLUTION)

	// Bad objectives change nothing and keep no solution.
	big := []i64{max(i64), 1}
	testing.expect_value(
		t,
		loki_minimize(h, raw_data(lits), raw_data(big), 2, nil, nil, 0),
		ERR_OVERFLOW,
	)
	testing.expect_value(t, loki_maximize(h, raw_data(lits), nil, -1, nil, nil, 0), ERR_COUNT)
	testing.expect_value(t, loki_minimize(h, nil, nil, 0, nil, nil, 1), ERR_NULL)
	bad := []i32{x, 9}
	testing.expect_value(t, loki_minimize(h, nil, nil, 0, raw_data(bad), nil, 2), ERR_INT_VAR)
	testing.expect_value(t, loki_objective_value(h, nil), ERR_NULL)

	// No solution at all.
	impossible := []i32{loki_new_int(h, 0, 1)}
	testing.expect_value(t, loki_add_int_linear(h, raw_data(impossible), nil, 1, GE, 2), OK)
	testing.expect_value(t, loki_minimize(h, nil, nil, 0, raw_data(vars), nil, 2), UNSAT)
	testing.expect_value(t, loki_objective_value(h, &value), ERR_NO_SOLUTION)
}

// Brute force: small random models, minimized and maximized through the C
// API, against every assignment.
@(test)
capi_optimize_matches_brute_force :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	rand.reset(16)
	for round in 0 ..< 150 {
		lo := [2]i64{i64(rand.int_max(4)) - 2, i64(rand.int_max(3)) - 1}
		hi := [2]i64{lo[0] + i64(rand.int_max(4)), lo[1] + i64(rand.int_max(4))}
		cs := [2]i64{i64(rand.int_max(7)) - 3, i64(rand.int_max(7)) - 3}
		k := i64(rand.int_max(7)) - 3
		op := i32(1 + rand.int_max(3))
		bw := [2]i64{i64(rand.int_max(9)) - 4, i64(rand.int_max(9)) - 4} // Boolean weights in the sum
		ow := [2]i64{i64(rand.int_max(9)) - 4, i64(rand.int_max(9)) - 4} // objective weights
		oc := [2]i64{i64(rand.int_max(9)) - 4, i64(rand.int_max(9)) - 4} // objective coefs
		maximize := rand.int_max(2) == 0

		h := loki_model_new()
		defer loki_model_free(h)
		vars := []i32{loki_new_int(h, lo[0], hi[0]), loki_new_int(h, lo[1], hi[1])}
		lits := []i32{loki_new_bool(h), loki_new_bool(h)}
		testing.expect_value(
			t,
			loki_add_int_linear(h, raw_data(vars), raw_data(cs[:]), 2, op, k),
			OK,
		)
		testing.expect_value(t, loki_add_linear(h, raw_data(lits), raw_data(bw[:]), 2, LE, 1), OK)

		best: Maybe(i64)
		for a in lo[0] ..= hi[0] {
			for b in lo[1] ..= hi[1] {
				for bits in 0 ..< 4 {
					s := cs[0] * a + cs[1] * b
					if !(s <= k if op == LE else s >= k if op == GE else s == k) {
						continue
					}
					p, q := i64(bits & 1), i64(bits >> 1)
					if bw[0] * p + bw[1] * q > 1 {
						continue
					}
					v := ow[0] * p + ow[1] * q + oc[0] * a + oc[1] * b
					if old, ok := best.?; !ok || (v > old if maximize else v < old) {
						best = v
					}
				}
			}
		}

		f := loki_maximize if maximize else loki_minimize
		r := f(h, raw_data(lits), raw_data(ow[:]), 2, raw_data(vars), raw_data(oc[:]), 2)
		want, ok := best.?
		if !ok {
			testing.expectf(t, r == UNSAT, "round %d: want UNSAT, got %d", round, r)
			continue
		}
		testing.expectf(t, r == SAT, "round %d: want SAT, got %d", round, r)
		value: i64
		loki_objective_value(h, &value)
		testing.expectf(
			t,
			value == want,
			"round %d: objective %d, brute force %d",
			round,
			value,
			want,
		)

		// The solution itself must have that objective and satisfy the model.
		xs: [2]i64
		loki_int_value(h, vars[0], &xs[0])
		loki_int_value(h, vars[1], &xs[1])
		p, q := i64(loki_value(h, lits[0])), i64(loki_value(h, lits[1]))
		testing.expectf(
			t,
			ow[0] * p + ow[1] * q + oc[0] * xs[0] + oc[1] * xs[1] == want,
			"round %d: solution",
			round,
		)
		if t.error_count > 0 {
			return
		}
	}
}

// No argument from C may reach a panic: random calls, many of them with bad
// arguments, on a few models. A panic would end the test binary. Every error
// must come with a message, and every success with none.
@(test)
capi_random_calls_never_panic :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	rand.reset(7)
	any_i32 :: proc() -> i32 {
		switch rand.int_max(6) {
		case 0:
			return 0
		case 1:
			return max(i32)
		case 2:
			return min(i32)
		case 3:
			return -1
		}
		return i32(rand.int_max(9)) - 4
	}
	any_i64 :: proc() -> i64 {
		switch rand.int_max(8) {
		case 0:
			return max(i64)
		case 1:
			return min(i64)
		case 2:
			return i64(loki.SUM_LIMIT)
		case 3:
			return -i64(loki.SUM_LIMIT) - 1
		}
		return i64(rand.int_max(21)) - 10
	}

	for _ in 0 ..< 40 {
		h := loki_model_new()
		defer loki_model_free(h)
		for _ in 0 ..< 60 {
			n := i32(rand.int_max(5)) - 1 // sometimes -1
			arr: [4]i32
			nums: [4]i64
			for i in 0 ..< 4 {
				arr[i] = any_i32()
				nums[i] = any_i64()
			}
			p := raw_data(arr[:]) if rand.int_max(8) != 0 else nil
			w := raw_data(nums[:]) if rand.int_max(3) != 0 else nil
			out32: i32
			out64: i64
			o32 := &out32 if rand.int_max(8) != 0 else nil
			o64 := &out64 if rand.int_max(8) != 0 else nil
			code: i32
			is_status := true // the result is a status, not a variable or value
			switch rand.int_max(17) {
			case 0, 1:
				code = loki_new_bool(h)
				is_status = false
			case 2:
				code = loki_new_int(h, any_i64(), any_i64())
				is_status = false
			case 3:
				code = loki_add_clause(h, p, n)
			case 4:
				code = loki_add_at_most_one(h, p, n)
			case 5:
				code = loki_add_exactly_one(h, p, n)
			case 6:
				code = loki_add_linear(h, p, w, n, any_i32(), any_i64())
			case 7:
				code = loki_add_int_linear(h, p, w, n, any_i32(), any_i64())
			case 8:
				code = loki_int_ge(h, any_i32(), any_i64(), o32)
			case 9:
				code = loki_int_le(h, any_i32(), any_i64(), o32)
			case 10:
				code = loki_int_eq(h, any_i32(), any_i64(), o32)
			case 11:
				code = loki_solve(h)
			case 12:
				code = loki_minimize(h, p, w, n, raw_data(arr[:]), w, i32(rand.int_max(3)))
			case 13:
				code = loki_maximize(h, p, w, n, raw_data(arr[:]), w, i32(rand.int_max(3)))
			case 14:
				code = loki_value(h, any_i32())
				is_status = false
			case 15:
				code = loki_int_value(h, any_i32(), o64)
			case 16:
				code = loki_objective_value(h, o64)
			}
			if code < 0 {
				testing.expectf(t, error_of(h) != "", "error %d without a message", code)
			} else if is_status || code >= 0 {
				testing.expectf(
					t,
					error_of(h) == "",
					"success %d with message %q",
					code,
					error_of(h),
				)
			}
			if t.error_count > 0 {
				return
			}
		}
	}
}

// An integer literal can need up to 4 new Boolean variables, so the room
// check asks for 4 before making any.
@(test)
capi_int_literals_stop_before_int32_runs_out :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	x := loki_new_int(h, 0, 10)
	lit: i32
	h.model.formula.num_vars = u32(max(i32)) - 3
	testing.expect_value(t, loki_int_eq(h, x, 5, &lit), ERR_LIMIT)
	testing.expect_value(t, error_of(h), "loki_int_eq: too many variables")
	testing.expect_value(t, h.model.formula.num_vars, u32(max(i32)) - 3)
	h.model.formula.num_vars = 0 // nothing was made for those variables
}

// Every call that changes the model drops the last solution.
@(test)
capi_every_change_drops_the_solution :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	begin_tracking(&tr)
	defer end_tracking(t, &tr)

	h := loki_model_new()
	defer loki_model_free(h)
	a := loki_new_bool(h)
	b := loki_new_bool(h)
	x := loki_new_int(h, 0, 3)
	lits := []i32{a, b}
	vars := []i32{x}
	lit: i32

	for change in 0 ..< 8 {
		testing.expect_value(t, loki_solve(h), SAT)
		testing.expect(t, loki_value(h, a) >= 0)
		switch change {
		case 0:
			loki_new_bool(h)
		case 1:
			loki_add_clause(h, raw_data(lits), 2)
		case 2:
			loki_add_at_most_one(h, raw_data(lits), 2)
		case 3:
			loki_add_exactly_one(h, raw_data(lits), 2)
		case 4:
			loki_add_linear(h, raw_data(lits), nil, 2, LE, 1)
		case 5:
			loki_new_int(h, 0, 1)
		case 6:
			loki_add_int_linear(h, raw_data(vars), nil, 1, LE, 2)
		case 7:
			loki_int_le(h, x, 1, &lit)
		}
		testing.expectf(
			t,
			loki_value(h, a) == ERR_NO_SOLUTION,
			"change %d kept the solution",
			change,
		)
	}
}

// At most one allows none; exactly one doesn't.
@(test)
capi_at_most_one_allows_none :: proc(t: ^testing.T) {
	for exactly in ([]bool{false, true}) {
		h := loki_model_new()
		defer loki_model_free(h)
		lits := []i32{loki_new_bool(h), loki_new_bool(h), loki_new_bool(h)}
		if exactly {
			loki_add_exactly_one(h, raw_data(lits), 3)
		} else {
			loki_add_at_most_one(h, raw_data(lits), 3)
		}
		for l in lits {
			unit := []i32{-l}
			loki_add_clause(h, raw_data(unit), 1)
		}
		testing.expect_value(t, loki_solve(h), UNSAT if exactly else SAT)
	}
}

// [z == 4] pins z: the largest z with it is 4, not 10.
@(test)
capi_int_eq_pins_the_value :: proc(t: ^testing.T) {
	h := loki_model_new()
	defer loki_model_free(h)
	z := loki_new_int(h, 0, 10)
	eq: i32
	testing.expect_value(t, loki_int_eq(h, z, 4, &eq), OK)
	unit := []i32{eq}
	loki_add_clause(h, raw_data(unit), 1)
	vars := []i32{z}
	testing.expect_value(t, loki_maximize(h, nil, nil, 0, raw_data(vars), nil, 1), SAT)
	value: i64
	loki_objective_value(h, &value)
	testing.expect_value(t, value, 4)
}
