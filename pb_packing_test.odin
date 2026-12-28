#+private
package loki

import "core:math/rand"
import "core:testing"
import "core:time"

// Check the original formula, not the recognition result. Include choices
// of either polarity, repeated and complementary objective terms, multiple
// alternatives consuming the same capacity and infeasible instances.
@(test)
pb_pack_enumeration :: proc(t: ^testing.T) {
	rand.reset(7641)
	for trial in 0 ..< 400 {
		m: Model
		defer model_destroy(&m)
		bits: [9]bool
		items: [9]Literal
		goals: [18]Literal
		costs: [18]int
		groups, width := 2 + rand.int_max(2), 2 + rand.int_max(2)
		n := groups * width
		for &l, j in items[:n] {
			x := new_bool_var(&m)
			l = x if rand.int_max(2) == 1 else lit_not(x)
			goals[2 * j], goals[2 * j + 1] = x, lit_not(x)
			costs[2 * j], costs[2 * j + 1] = rand.int_max(81) - 40, rand.int_max(81) - 40
		}
		for k in 0 ..< groups {
			group := items[k * width:][:width]
			switch (k + trial) % 3 {
			case 0:
				add_linear(&m, group, nil, .Eq, 1)
			case 1:
				add_exactly_one(&m, group)
			case 2:
				add_linear(&m, group, nil, .Le, 1); add_clause(&m, ..group)
			}
		}
		for b in 0 ..< 2 {
			row: [9]Literal
			w: [9]int
			size, total := 0, 0
			for i := b; i < n; i += 2 {
				row[size] = items[i]
				w[size] = 2 + rand.int_max(7)
				total += w[size]
				size += 1
			}
			add_linear(&m, row[:size], w[:size], .Le, rand.int_max(total))
		}
		goal := Goal {
			lits    = goals[:2 * n],
			weights = costs[:2 * n],
		}
		best := max(int)
		for mask in 0 ..< (1 << uint(n)) {
			for &bit, j in bits[:n] {bit = mask & (1 << uint(j)) != 0}
			if formula_satisfied(m.formula, bits[:n]) {
				best = min(best, goal_cost(goal, Snapshot{bools = bits[:n]}))
			}
		}
		s := Search {
			binary_search = .Auto,
		}
		result, cost, solution := model_minimize(&m, goal, search = &s)
		defer delete(solution)
		testing.expect(t, len(m.ints) == 0 && s.lp_work == 0 && s.lp_stats.root_calls == 0)
		if best == max(int) {
			testing.expect_value(t, result, Result.Unsat)
		} else if testing.expect_value(t, result, Result.Sat) {
			testing.expect(t, s.optimal && formula_satisfied(m.formula, solution))
			testing.expect_value(t, cost, best)
			testing.expect_value(t, goal_cost(goal, Snapshot{bools = solution}), best)
			testing.expect_value(t, s.bound, best)
		}
	}
}

// After scaling by two, three choices require at least seven units.
// The two bins together can hold only six. Each item fits on its own.
@(test)
pb_pack_excess :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x: [6]Literal
	for &l in x {l = new_bool_var(&m)}
	for i in 0 ..< 3 {add_exactly_one(&m, x[2 * i:][:2])}
	add_linear(&m, []Literal{x[0], x[2], x[4]}, []int{4, 4, 6}, .Le, 7)
	add_linear(&m, []Literal{x[1], x[3], x[5]}, []int{4, 4, 6}, .Le, 6)
	s := Search {
		binary_search = .Auto,
	}
	r, _, bits := model_minimize(&m, Goal{lits = x[:]}, search = &s)
	defer delete(bits)
	testing.expect_value(t, r, Result.Unsat)
	testing.expect(t, s.solutions == 0 && s.decisions == 0 && s.lp_stats.root_calls == 0)
}

// Cost offsets can be much larger than the scaled price calculation.
// With one unit more than the supported range, fall back without
// changing the original objective or losing any constraints.
@(test)
pb_pack_range :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x: [4]Literal
	for &l in x {l = new_bool_var(&m)}
	add_linear(&m, x[:2], nil, .Eq, 1)
	add_linear(&m, x[2:], nil, .Eq, 1)
	add_linear(&m, []Literal{x[0], x[2]}, []int{2048, 2047}, .Le, 2048)
	add_linear(&m, []Literal{x[1], x[3]}, []int{2, 3}, .Le, 4)
	base := SUM_LIMIT / 32
	for extra in 0 ..= 1 {
		weights := []int{base + 1_000_000_000 + extra, base, base + 2, base}
		s := Search {
			binary_search = .Auto,
		}
		g := Goal {
			lits    = x[:],
			weights = weights,
		}
		r, value, bits := model_maximize(&m, g, search = &s)
		defer delete(bits)
		testing.expect_value(t, r, Result.Sat)
		testing.expect_value(t, value, weights[0] + weights[3])
		testing.expect(t, s.optimal && s.bound == value && formula_satisfied(m.formula, bits))
		testing.expect_value(t, s.lp_stats.root_calls, extra)
	}
}

@(test)
pb_pack_reject_partial :: proc(t: ^testing.T) {
	m: Model
	defer model_destroy(&m)
	x, y, z := new_bool_var(&m), new_bool_var(&m), new_bool_var(&m)
	lits := []Literal{x, y, z}
	add_linear(&m, lits, []int{2, 3, 4}, .Le, 5)
	add_clause(&m, x, y, z)
	add_clause(&m, lit_not(x), lit_not(y))
	add_clause(&m, lit_not(x), lit_not(z))
	check :: proc(m: ^Model) -> bool {
		p := PB_Packing {
			items = make([]PB_Item, 3),
		}
		defer delete(p.items)
		defer delete(p.bins)
		defer delete(p.groups)
		return pb_pack_shape(&p, m.formula)
	}
	testing.expect(t, !check(&m))
	add_clause(&m, lit_not(z), lit_not(y))
	testing.expect(t, check(&m))
	add_clause(&m, lit_not(x), lit_not(x))
	testing.expect(t, !check(&m))
}

@(test)
pb_pack_hints_and_stop :: proc(t: ^testing.T) {
	cancel :: proc(data: rawptr, _: []int) {(^bool)(data)^ = true}
	for hint in ([]bool{false, true}) {
		m: Model
		defer model_destroy(&m)
		x: [6]Literal
		for &l in x {l = new_bool_var(&m)}
		add_linear(&m, x[:3], nil, .Eq, 1)
		add_linear(&m, x[3:], nil, .Eq, 1)
		add_linear(&m, []Literal{x[0], x[3]}, []int{3, 3}, .Le, 4)
		add_linear(&m, []Literal{x[1], x[4]}, []int{4, 4}, .Le, 4)
		add_linear(&m, []Literal{x[2], x[5]}, []int{5, 5}, .Le, 5)
		if hint {
			add_hint(&m, x[1], true)
			add_hint(&m, x[5], true)
		}
		g := Goal {
			lits    = x[:],
			weights = {7, 1, 2, 10, 3, 1},
		}
		stop := false
		s := Search {
			binary_search = .Auto,
			stop          = &stop,
			on_solution   = cancel,
			data          = &stop,
		}
		r, v, bits := model_maximize(&m, g, search = &s)
		defer delete(bits)
		testing.expect_value(t, r, Result.Sat)
		testing.expect(t, stop && !s.optimal && s.proven_goals == 0 && s.solutions == 1)
		testing.expect(t, s.bound >= 12 && s.bound <= 17 && formula_satisfied(m.formula, bits))
		if hint {testing.expect_value(t, v, 2)}
		s.stop = nil
		s.on_solution = nil
		r2, v2, bits2 := model_maximize(&m, g, search = &s)
		defer delete(bits2)
		testing.expect_value(t, r2, Result.Sat)
		testing.expect_value(t, v2, 12)
		testing.expect(t, s.optimal && s.bound == 12 && s.proven_goals == 1)
		s.time_limit = time.Nanosecond
		r3, _, bits3 := model_maximize(&m, g, search = &s)
		defer delete(bits3)
		testing.expect_value(t, r3, Result.Unknown)
		testing.expect(t, !s.optimal && s.solutions == 0 && s.bound >= 12)
	}
}
