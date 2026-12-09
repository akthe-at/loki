package tests

import loki ".."
import "core:slice"
import "core:testing"

// Extreme is which of the three constraints a brute-force case checks.
@(private = "file")
Extreme :: enum {
	Max,
	Min,
	Abs,
}

// the_answer is what target must be for these values of the variables.
@(private = "file")
the_answer :: proc(kind: Extreme, values: []int) -> int {
	switch kind {
	case .Max:
		return slice.max(values)
	case .Min:
		return slice.min(values)
	case .Abs:
		return abs(values[0])
	}
	return 0
}

// fixed_model makes target (from -10 to 10) and one variable per domain,
// adds kind's constraint over them, and fixes each variable to its value.
// pick says which variable goes where: the constraint is over
// vars[pick[0]], vars[pick[1]], ..., so a variable can appear twice.
@(private = "file")
fixed_model :: proc(
	m: ^loki.Model,
	kind: Extreme,
	domains: [][]int,
	pick: []int,
	values: []int,
) -> loki.Int_Var {
	target := loki.new_int_var(m, -10, 10)
	vars := make([]loki.Int_Var, len(domains))
	defer delete(vars)
	for d, i in domains {
		vars[i] = loki.new_int_var_from_values(m, d)
	}
	args := make([]loki.Int_Var, len(pick))
	defer delete(args)
	for p, i in pick {
		args[i] = vars[p]
	}
	switch kind {
	case .Max:
		loki.add_max_equality(m, target, args)
	case .Min:
		loki.add_min_equality(m, target, args)
	case .Abs:
		loki.add_abs_equality(m, target, args[0])
	}
	for x, i in vars {
		loki.add_int_linear(m, {x}, nil, .Eq, values[i])
	}
	return target
}

// check_every_value fixes the variables to every combination of values from
// their domains, and checks that target has exactly one value left, the
// right one: minimizing and maximizing it give the same answer.
@(private = "file")
check_every_value :: proc(t: ^testing.T, kind: Extreme, domains: [][]int, pick: []int) {
	values := make([]int, len(domains))
	defer delete(values)
	picked := make([]int, len(pick))
	defer delete(picked)
	at := make([]int, len(domains)) // at[i]: index into domains[i]
	defer delete(at)

	for {
		for d, i in domains {
			values[i] = d[at[i]]
		}
		for p, i in pick {
			picked[i] = values[p]
		}
		want := the_answer(kind, picked)

		low, high: int
		for maximize in ([]bool{false, true}) {
			m: loki.Model
			defer loki.model_destroy(&m)
			target := fixed_model(&m, kind, domains, pick, values)
			goal := loki.Goal {
				vars = {target},
			}
			result: loki.Result
			solution: []bool
			if maximize {
				result, high, solution = loki.model_maximize(&m, goal)
			} else {
				result, low, solution = loki.model_minimize(&m, goal)
			}
			delete(solution)
			if !testing.expectf(t, result == .Sat, "%v of %v: %v", kind, picked, result) {
				return
			}
		}
		if !testing.expectf(
			t,
			low == want && high == want,
			"%v of %v: target can be %d..%d, want only %d",
			kind,
			picked,
			low,
			high,
			want,
		) {
			return
		}

		// next combination, like an odometer
		i := 0
		for i < len(domains) {
			at[i] += 1
			if at[i] < len(domains[i]) {
				break
			}
			at[i] = 0
			i += 1
		}
		if i == len(domains) {
			return
		}
	}
}

@(test)
max_equality_takes_the_largest :: proc(t: ^testing.T) {
	check_every_value(t, .Max, {{-3, -1, 2}, {0, 1, 2}, {-2, 4}}, {0, 1, 2})
}

@(test)
min_equality_takes_the_smallest :: proc(t: ^testing.T) {
	check_every_value(t, .Min, {{-3, -1, 2}, {0, 1, 2}, {-2, 4}}, {0, 1, 2})
}

@(test)
max_and_min_of_one_variable_is_that_variable :: proc(t: ^testing.T) {
	check_every_value(t, .Max, {{-4, 0, 7}}, {0})
	check_every_value(t, .Min, {{-4, 0, 7}}, {0})
}

// A variable may appear more than once.
@(test)
max_and_min_allow_repeats :: proc(t: ^testing.T) {
	check_every_value(t, .Max, {{-3, 1, 5}, {0, 2}}, {0, 1, 0})
	check_every_value(t, .Min, {{-3, 1, 5}, {0, 2}}, {0, 1, 0})
}

// Negative, zero and positive values, with holes in the domain.
@(test)
abs_equality_takes_the_size :: proc(t: ^testing.T) {
	check_every_value(t, .Abs, {{-7, -4, -1, 0, 3, 5, 9}}, {0})
}

@(test)
abs_equality_of_only_negative_or_only_positive :: proc(t: ^testing.T) {
	check_every_value(t, .Abs, {{-6, -5, -2}}, {0})
	check_every_value(t, .Abs, {{2, 3, 8}}, {0})
}

// The target is a variable like any other: the constraint works in both
// directions, and the optimizer can push on it.
@(test)
max_equality_as_an_objective :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 5)
	y := loki.new_int_var(&m, 0, 5)
	z := loki.new_int_var(&m, 0, 5)
	largest := loki.new_int_var(&m, 0, 100)
	loki.add_max_equality(&m, largest, {x, y, z})
	loki.add_int_linear(&m, {x, y, z}, nil, .Ge, 10)

	// 10 shared by three as evenly as it goes: 4 + 3 + 3
	result, cost, solution := loki.model_minimize(&m, {vars = {largest}})
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, cost, 4)
	values := []int {
		loki.int_value(&m, x, solution),
		loki.int_value(&m, y, solution),
		loki.int_value(&m, z, solution),
	}
	testing.expectf(t, slice.max(values) == 4, "values %v", values)
}

@(test)
min_equality_as_an_objective :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 5)
	y := loki.new_int_var(&m, 0, 5)
	z := loki.new_int_var(&m, 0, 5)
	smallest := loki.new_int_var(&m, -100, 100)
	loki.add_min_equality(&m, smallest, {x, y, z})
	loki.add_int_linear(&m, {x, y, z}, nil, .Le, 10)

	// 10 shared by three: the smallest share is at most 3
	result, value, solution := loki.model_maximize(&m, {vars = {smallest}})
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, value, 3)
}

// A target that can't take the answer makes the model Unsat.
@(test)
max_equality_unsat_when_target_cant_reach :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 5, 7)
	y := loki.new_int_var(&m, 0, 9)
	target := loki.new_int_var(&m, 0, 4)
	loki.add_max_equality(&m, target, {x, y})
	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Unsat)
}

// Inside a rule, every piece of the constraint belongs to the rule, so an
// Unsat answer names it.
@(test)
max_equality_inside_a_rule :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_int_var(&m, 0, 5)
	y := loki.new_int_var(&m, 0, 5)
	target := loki.new_int_var(&m, 0, 10)

	loki.begin_rule(&m, "target is the max")
	loki.add_max_equality(&m, target, {x, y})
	loki.end_rule(&m)
	loki.begin_rule(&m, "target is 9")
	loki.add_int_linear(&m, {target}, nil, .Eq, 9)
	loki.end_rule(&m)

	result, solution, broken := loki.model_explain(&m)
	defer delete(solution)
	defer delete(broken)
	testing.expect_value(t, result, loki.Result.Unsat)
	testing.expectf(
		t,
		len(broken) == 2 &&
		slice.contains(broken, "target is the max") &&
		slice.contains(broken, "target is 9"),
		"broken %v",
		broken,
	)
}

// A model with a count of true literals in it: the number of nights each of
// three doctors works, over 7 nights, as even as it can be.
@(test)
mixed_linear_counts_literals_into_an_integer :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	NIGHTS :: 7
	works: [3][NIGHTS]loki.Literal
	nights: [3]loki.Int_Var
	for d in 0 ..< 3 {
		for n in 0 ..< NIGHTS {
			works[d][n] = loki.new_bool_var(&m)
		}
		nights[d] = loki.new_int_var(&m, 0, NIGHTS)
		// nights[d] = the number of works[d][n] that are true
		loki.add_mixed_linear(&m, works[d][:], nil, {nights[d]}, {-1}, .Eq, 0)
	}
	for n in 0 ..< NIGHTS {
		loki.add_exactly_one(&m, {works[0][n], works[1][n], works[2][n]})
	}
	most := loki.new_int_var(&m, 0, NIGHTS)
	loki.add_max_equality(&m, most, nights[:])

	result, cost, solution := loki.model_minimize(&m, {vars = {most}})
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, cost, 3) // 3 + 2 + 2
	total := 0
	for d in 0 ..< 3 {
		count := 0
		for n in 0 ..< NIGHTS {
			count += 1 if loki.lit_is_true(works[d][n], solution) else 0
		}
		testing.expect_value(t, loki.int_value(&m, nights[d], solution), count)
		total += count
	}
	testing.expect_value(t, total, NIGHTS)
}

// Weights and coefficients both count: hours = 8 per day shift worked plus
// 12 per night shift worked, minus 2 per hour of leave.
@(test)
mixed_linear_uses_weights_and_coefs :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	day := loki.new_bool_var(&m)
	night := loki.new_bool_var(&m)
	leave := loki.new_int_var(&m, 3, 3)
	hours := loki.new_int_var(&m, -100, 100)
	loki.add_clause(&m, day)
	loki.add_clause(&m, night)
	// 8 day + 12 night - 2 leave - hours = 0
	loki.add_mixed_linear(&m, {day, night}, {8, 12}, {leave, hours}, {-2, -1}, .Eq, 0)

	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect_value(t, loki.int_value(&m, hours, solution), 14)
}
