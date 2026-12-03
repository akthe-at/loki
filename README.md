# loki

Howdy, I bet you're wondering how you got here and what this is? Honestly, I am too. This repo is me playing with the Odin language while also trying to learn about SAT solvers at the same time. My programming background is pretty much all higher level languages (Go, Python, R, SQL) where I never had to manage memory...probably going to be a few learning experiences here. 

My long-term (very long-term) dream is a CP-SAT style constraint solver written in plain Odin. Step one was getting a real CDCL SAT solver working, and that's done now: it's a tested, reasonably fast SAT library, which I'm calling milestone 1 / v0.1.0.

> **heads up:** this is a learning project and not production ready...yet...don't trust it with anything important yet. The API *will* change once I start working on the CP stuff (soon)...

## where it's at

loki reads a DIMACS `.cnf` file (or an OPB `.opb` file, for problems with weighted sums) and tells you SAT or UNSAT (and gives you the answer if it's SAT). You can use it from the command line or as an Odin package, and there's a small model-building API now, so you don't have to write the clauses yourself.

what's in it, roughly in the order I built it:

- literal encoding: `2v` for x, `2v+1` for NOT x, so flipping a literal is just `l ~ 1`. 0-based vars internally (same trick CP-SAT uses, turns out)
- a DIMACS parser that returns errors instead of crashing on bad files
- unit propagation with two watched literals
- conflict analysis (1UIP) w/ clause learning and backjumping
- VSIDS decision heuristic, on a binary heap (picking a variable used to be a full scan)
- restarts (geometric by default, Luby is there too) and phase saving
- learned clause cleanup using LBD
- blocking literals in the watch lists, plus a fast path for binary clauses
- learned clause minimization (MiniSat-style recursive, from [Sörensson & Biere 2009](https://fmv.jku.at/papers/SoerenssonBiere-SAT09.pdf)): drops literals the rest of the clause already implies, which cuts about 20–40% of learned literals
- a model API on top: make variables, add clauses, and say things like "at most k of these are true". Small groups get the plain pairwise encoding, bigger ones use Sinz's sequential counter. There's at least / exactly too
- all the clauses live in one big block of memory now (MiniSat-style arena) instead of each one being its own allocation. Watch entries got packed down to 8 bytes, and the arena squeezes out deleted clauses once they pile up. Same search as before, just faster
- assumptions: solve again on the same solver with "what if these are true?", keeping everything it learned. If the answer is no, it tells you which assumptions were to blame
- optimization: `model_minimize` / `model_maximize` find the best answer and prove nothing beats it, weights (and negative weights) included. `model_minimize_lex` does several goals in priority order, like "cover every shift first, then keep it cheap". Give it a time limit and it hands back the best answer it found so far, says whether that's proven best, and how far off it could be (CP-SAT's feasible vs optimal, and its objective bound)
- large neighbourhood search (LNS), CP-SAT's main trick for scheduling: while it optimizes, loki keeps the best answer, frees a slice of the model (random variables, a patch of the constraint graph, or a few random constraints), holds the rest still, and looks for something better in the slice. The slice grows when the tries finish and shrinks when they don't. On a 32-person roster it's the difference between stalling at 431–435 covered slots and reaching 470–478 in a minute
- hints: `add_hint(&m, x, true)` or `add_hint(&m, shifts, 3)` say where to start looking, like CP-SAT's `AddHint`. Last week's roster makes a good starting point for this week's
- named rules: wrap constraints in `begin_rule` / `end_rule`, and when the model is Unsat, `model_explain` tells you which rules clash instead of just shrugging
- native linear constraints: `add_linear` takes weighted sums like `3a + 2b + c <= 4` (or `>=`, `=`) and the solver reasons about the sum directly instead of turning it into piles of clauses. They can have on/off switches too (CP-SAT calls these enforcement literals). For a year-long roster that's 14.6k variables instead of 1M
- OPB files: the standard text format for pseudo-Boolean problems (clauses plus weighted sums, and a `min:` objective), so you can hand loki a problem written by some other program. The CLI can print its answer in the standard competition format too, which is what scripts that call solvers usually expect
- search limits: a conflict budget, a time limit, a deterministic-time budget, and a stop flag. Hit one and you get `Unknown` back instead of waiting forever, and the solver's still good to use after. Deterministic time counts work instead of reading the clock (CP-SAT does the same), so a run with that budget does the exact same search every time, on any machine
- integer variables: `new_int_var(&m, 0, 100)`, or a list of values with holes in it, and `add_int_linear` for things like `3x + 2y - z <= 12`. The solver keeps a lower and upper bound per integer and tightens them directly, explaining each step so it can still learn from conflicts (lazy clause generation). The yes/no literals like `[x >= 5]` only get made when something needs one, so `0..1_000_000_000_000` costs the same as `0..1`. Objectives can mix integers and Booleans now too
- an LP relaxation, CP-SAT style: a dual simplex runs inside the search and bounds the objective, and since floating point can't be trusted, every conclusion it draws is redone exactly in integers (its multipliers add up the model's own constraints) before the solver learns from it. Knapsack-ish problems that took minutes take milliseconds. The LP also gets the at-most-one groups it finds in your clauses (and at level 2 the clauses themselves), added only when its solution breaks them
  At level 2 the root also tries CG and MIR cuts from integer combinations of LP rows.
- tests: unit tests for the internals, plus whole solves against the benchmark files

### how fast?

Compared to [gophersat](https://github.com/crillab/gophersat) (a Go CDCL solver) and [MiniSat](https://github.com/niklasso/minisat) 2.2 (the classic C++ one, run with `-no-pre` since loki doesn't preprocess either) on my not-very-fast machine, median of 10 runs, one solve at a time:

| benchmark set | loki | gophersat | MiniSat |
|---|---|---|---|
| bmc (13 hardware verification files) | 4.6 s | 10.7 s | 2.5 s |
| uuf250 (5 hard random Unsat files) | 8.4 s | 19.3 s | 15.0 s |
| qg (3 quasigroup files) | 3.3 s | 6.8 s | 3.3 s |

Clause minimization made loki about 18% faster overall (22.5 s → 18.4 s for all 21 files), and the clause arena took another ~16% off on top of that. loki ties MiniSat on qg now, but bmc is still where MiniSat leaves me in the dust.


## using it

You need [Odin](https://odin-lang.org/) (I'm currently using `dev-2026-11` nightly).

### command line

```sh
odin build cmd/loki -o:speed -out:loki
./loki some_problem.cnf
```

It prints the result, checks any SAT answer against the original problem, and shows some stats (conflicts, decisions, restarts, learned clauses, how many learned literals minimization removed...). Build with `-define:LOKI_PROFILE=true` to also see where the time goes.

A file ending in `.opb` gets read as OPB. A few flags:

```sh
./loki --format competition problem.opb # just the answer: "s SATISFIABLE" + a "v" line, like other solvers print
./loki --time-limit 2 problem.cnf       # give up after 2 seconds (prints Unknown)
./loki --max-conflicts 100000 problem.cnf
./loki --max-work 10 problem.opb # about 10 seconds of counted work: the same search on every run
```

An OPB file with a `min:` line gets optimized: each better answer prints `o <cost>` as it's found, and the end says `OPTIMUM FOUND`, or `SATISFIABLE` with the best one so far if a limit (or Ctrl-C) stopped it first.

Ctrl-C (or a `docker stop`) stops the solve cleanly too. Swapping loki in for [gophersat](https://github.com/crillab/gophersat)? `--format gophersat` copies its output exactly, quirks and all.

### as an Odin package

Odin doesn't have a package manager, so the easy way is to clone loki into your project and import the folder:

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
	if result == .Sat {
		fmt.println("x1 =", solution[0]) // solution is 0-based: DIMACS var 1 is solution[0]
	}
}

```

If you want more control (settings like restarts, phase saving or clause minimization, or stats after the solve), use `parse_dimacs` + `solver_make` + `solve` directly. `api.odin` shows how they fit together.

### building a model

Writing DIMACS by hand gets old fast. With a `Model` you make variables and add constraints in code:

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

for t, i in toppings {
	if loki.lit_is_true(t, solution) {
		fmt.println(names[i])
	}
}
```

Want the *best* answer and not just any answer? Swap `model_solve` for `model_minimize` and give it something to minimize, with optional weights:

```odin
cost := [5]int{2, 1, 3, 4, 2} // what each topping costs
result, total, solution := loki.model_minimize(&m, {lits = toppings[:], weights = cost[:]})
defer delete(solution)
// total is the cheapest pizza that follows the rules, and loki has proven nothing's cheaper
```

On a big problem, set limits with a `Search` and take the best answer found in time. It also tells you what it found along the way:

```odin
on_solution :: proc(data: rawptr, costs: []int) {fmt.println("found one costing", costs[0])}
search := loki.Search{time_limit = 60 * time.Second, on_solution = on_solution}
result, total, solution := loki.model_minimize(&m, {lits = toppings[:], weights = cost[:]}, context.allocator, &search)
// result is .Sat once anything was found; search.optimal says whether total is proven best,
// and search.bound is the lowest cost that could still exist
```

LNS is on by default (`no_lns = true` turns it off, and `seed` picks its random choices). It takes most of the time, which finds good answers much sooner but makes proving the very best slower; for a small model that's quick either way.

And if a model turns out Unsat, name your rules so loki can tell you why:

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

Sums with weights go in as one constraint with `add_linear`:

```odin
// a budget: mushroom 2, olive 1, pepper 3, ham 4, pineapple 2, and at most 6 total
loki.add_linear(&m, toppings[:], cost[:], .Le, 6)

// only when the "fancy" switch is on: at least 2 of olive, pepper, pineapple
fancy := loki.new_bool_var(&m)
loki.add_linear(&m, {toppings[1], toppings[2], toppings[4]}, nil, .Ge, 2, {fancy})
```

Integers work the same way: make one with a range (or a list of values), add sums over them, and read the value back out of the solution:

```odin
slices := loki.new_int_var(&m, 1, 8)        // how many slices to cut
guests := loki.new_int_var_from_values(&m, {2, 3, 4, 6})
loki.add_int_linear(&m, {slices, guests}, {1, -1}, .Ge, 0) // at least one slice each

result, best, solution := loki.model_minimize(&m, {vars = {slices}})
defer delete(solution)
n := loki.int_value(&m, slices, solution)
```

There are a few bigger ones in `examples/`:

```sh
odin run examples/sudoku
odin run examples/nqueens -- 8
odin run examples/roster
odin run examples/nights -- 4   # 2 doctors, 7 nights, at most 4 each (try 3: Unsat, and it says which rules clash)
odin run examples/stations      # cheapest set of fire stations that reaches every town
odin run examples/year -o:speed # 40 doctors, a whole year of shifts (add -- --counter to see the old way)
odin run examples/knapsack      # load a van for the most money: integer amounts, a roof box you can rent (try -- --random 10 --seed 3)
```

### tests and benchmarks

```sh
odin test . -define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true     # internals
odin test tests -define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true # public API

scripts/fetch_bench.sh            # download the SATLIB random sets into bench/
scripts/fetch_bench.sh structured # and the structured ones (bmc, qg, ...)
scripts/bench.sh                  # run them all and check every answer
```

## what I'm working on / towards

- [x] a real CDCL SAT solver (milestone 1, v0.1.0)
- [x] a model API with "at most / at least / exactly k of these" constraints
- [x] optimization: best answer + proof, several goals in priority order, and "why is this Unsat?"
- [x] native linear constraints (weighted sums, with on/off switches)
- [x] OPB files, competition-format output, and search limits
- [x] integer variables with lazy clause generation (bounds propagation, literals made on demand)
- [x] an LP relaxation, CP-SAT style (dual simplex inside the search, exact integer explanations)
- [x] deterministic time, solution hints, and large neighbourhood search while optimizing
- [x] at-most-one groups found in the clauses, and clauses in the LP (as lazy rows), so it bounds problems written as clauses
- [x] opt-in Boolean branching guidance from the LP solution (`lp_phase` and `.Full_Guided`)
- [x] a faster LP: bound flipping, cost perturbation, a sparse LU of its basis, dual steepest-edge pricing, and values updated after each pivot
- [x] root CG and MIR cuts at linearization level 2
- [ ] make LP guidance selective by using it when the relaxation covers enough of the model and has a usable value for the selected variable
- [ ] improve root row selection and cut selection to reduce time to a verified optimum on hard optimization models
- [ ] a C API, so it can be used from other languages

My overall performance goal is to try and get something nearly on par with CP-SAT. Compare time to the first feasible solution and to a verified optimum across seeds and model families. Because of this...for now...we will keep `.Capped` as the default root policy and `lp_phase` off while testing whether stronger LP search improves those results reliably.

I've got a couple real-world use cases for this at work and in personal projects that I want an alternative to CP-SAT to use with.

Currently, in my head...the plan is for this to be a general library other people can use too, not just from Odin: eventually from Python, R, Go (no cgo way?), and maybe others but I know I would use it from those languages at least.

## license

zlib licensed, see [LICENSE](LICENSE).
