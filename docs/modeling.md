# Modeling in Odin

## Solve a DIMACS file

Clone Loki next to your Odin source file. The import below uses the folder name.

```sh
git clone https://github.com/akthe-at/loki.git
```

```odin
package main

import "core:fmt"
import loki "loki"

main :: proc() {
	result, solution, err := loki.solve_file("puzzle.cnf")
	if err != nil {
		fmt.eprintln("couldn't read it:", err)
		return
	}
	defer delete(solution)

	fmt.println(result) // Sat or Unsat
	if result == .Sat && len(solution) > 0 {
		fmt.println("x1 =", solution[0]) // solution is 0-based: DIMACS var 1 is solution[0]
	}
}
```

For solver settings and statistics, see how [api.odin](../api.odin) calls `parse_dimacs`, `solver_make` and `solve`.

## Choose two toppings

Let's order a pizza. I want two toppings, one of them has to be pineapple, and I refuse to eat ham with pineapple. Put this inside `main` in place of the file reader.

```odin
m: loki.Model
defer loki.model_destroy(&m)

names := [5]string{"mushroom", "olive", "pepper", "ham", "pineapple"}
toppings: [5]loki.Literal
for &t in toppings {
	t = loki.new_bool_var(&m)
}

loki.add_exactly(&m, toppings[:], 2) // exactly two toppings
loki.add_clause(&m, loki.lit_not(toppings[3]), loki.lit_not(toppings[4])) // not ham AND pineapple
loki.add_clause(&m, toppings[4]) // but pineapple, definitely

result, solution := loki.model_solve(&m)
defer delete(solution)

if result == .Sat {
	for t, i in toppings {
		if loki.lit_is_true(t, solution) {
			fmt.println(names[i])
		}
	}
}
```

## Minimize the cost

To get the cheapest pizza, replace the block starting at `model_solve` with the following.

```odin
cost := [5]int{2, 1, 3, 4, 2} // what each topping costs
result, total, solution := loki.model_minimize(&m, {lits = toppings[:], weights = cost[:]})
defer delete(solution)
if result == .Sat {
	fmt.println("Cheapest pizza costs", total) // 3 for olive and pineapple
}
```

## Stop early

For a larger problem, import `"core:time"` and pass a `Search` to `model_minimize`. The callback prints each improvement.

```odin
on_solution :: proc(data: rawptr, costs: []int) {fmt.println("found one costing", costs[0])}
search := loki.Search{time_limit = 60 * time.Second, on_solution = on_solution}
result, total, solution := loki.model_minimize(&m, {lits = toppings[:], weights = cost[:]}, context.allocator, &search)
defer delete(solution)
// result is .Sat once anything was found; search.optimal says whether total is proven best,
// and search.bound is the lowest cost that could still exist
```

In Odin, `loki.add_hint(&m, x, true)` suggests a value. Set `search.prioritize_hints = true` to also try hinted Booleans in caller order after propagation and assumptions. The first mention sets the position and the last sets the initial phase. Saved phases, integer channels and explicit LP guidance still apply. Priority ends at the first conflict or solution and stays off for later objectives and LNS. Each `model_solver_solve` call starts a new pass with the solver’s current phases.

Large neighborhood search (LNS) is on by default (`no_lns = true` turns it off, and `seed` picks its random choices). It can find a good solution quickly at the expense of time spent proving optimality.

## Explain an infeasible model

Wrap constraints in named rules and call `model_explain` to find a set of rules that clash.

```odin
loki.begin_rule(&m, "no ham and pineapple")
loki.add_clause(&m, loki.lit_not(toppings[3]), loki.lit_not(toppings[4]))
loki.end_rule(&m)
// ...more rules...

result, solution, broken := loki.model_explain(&m)
defer delete(solution)
defer delete(broken)
// one solve: on Sat you get the solution, on Unsat the names of rules that can't all hold together
```

## Weighted sums

Use `add_linear` for a budget or a conditional rule.

```odin
// a budget: mushroom 2, olive 1, pepper 3, ham 4, pineapple 2, and at most 6 total
loki.add_linear(&m, toppings[:], cost[:], .Le, 6)

// only when the "fancy" switch is on: at least 2 of olive, pepper, pineapple
fancy := loki.new_bool_var(&m)
loki.add_linear(&m, {toppings[1], toppings[2], toppings[4]}, nil, .Ge, 2, {fancy})
```

## Integer variables

Give each variable a range or a list of allowed values. Here each guest needs at least one slice.

```odin
slices := loki.new_int_var(&m, 1, 8)        // how many slices to cut
guests := loki.new_int_var_from_values(&m, {2, 3, 4, 6})
loki.add_int_linear(&m, {slices, guests}, {1, -1}, .Ge, 0) // at least one slice each

result, best, solution := loki.model_minimize(&m, {vars = {slices}})
defer delete(solution)
n := loki.int_value(&m, slices, solution)
```

Use `add_max_equality`, `add_min_equality`, or `add_abs_equality` to tie a new integer to the maximum, minimum, or absolute value of other integers. You can then optimize that integer. For example, if `nights` holds the number of nights each doctor works, you can minimize the largest workload.

```odin
most := loki.new_int_var(&m, 0, 28)
loki.add_max_equality(&m, most, nights)
result, best, solution := loki.model_minimize(&m, {vars = {most}})
defer delete(solution)
```

These three constraints use native propagation by default. For example, the solver can cap the largest workload as soon as it knows each doctor's upper bound. Build with `-define:LOKI_NATIVE_LIN_MAX=false` to compare with the encoding based on linear constraints and Boolean literals.

`add_mixed_linear` sums literals and integers in one constraint. For example, it can set `nights[d]` equal to the number of shifts assigned to doctor `d`.

See [examples](../examples) for complete programs.
