# loki

Howdy, I bet you're wondering how you got here and what this is? Honestly, I am too. This repo is me playing with the Odin language while also trying to learn about SAT solvers at the same time. My programming background is pretty much all higher level languages (Go, Python, R, SQL) where I never had to manage memory...probably going to be a few learning experiences here. 

My long-term (very long-term) dream is a CP-SAT style constraint solver written in plain Odin. Step one was getting a real CDCL SAT solver working, and that's done now: it's a tested, reasonably fast SAT library, which I'm calling milestone 1 / v0.1.0.

> **heads up:** this is a learning project and not production ready...yet...don't trust it with anything important yet. The API *will* change once I start working on the CP stuff (soon)...

## where it's at

loki reads a DIMACS `.cnf` file (or an OPB `.opb` file, for problems with weighted sums) and tells you SAT or UNSAT (and gives you the answer if it's SAT). You can use it from the command line or as an Odin package, and there's a small model-building API now, so you don't have to write the clauses yourself.

### what it can do

- **Build models in Odin.** Use Boolean and integer variables, clauses, “exactly k” rules, and weighted sums that can be switched on or off.
- **Optimize a solution.** Minimize or maximize a weighted objective, or rank several goals in priority order. If time runs out, get the best solution found so far (if any), an objective bound, and whether the solution is proven optimal.
- **Find out why a model is unsatisfiable.** Name your rules to see which ones clash, or try different assumptions on the same solver and keep what it learned between runs.
- **Control the search.** Give it a starting hint (like last week’s roster), set time, work, or conflict limits, or stop a run early.

The SAT solver uses CDCL with watched literals, VSIDS, and restarts. Optimization also uses large neighbourhood search and an LP relaxation for objective bounds. See [model examples](#building-a-model) and [tests and benchmarks](#tests-and-benchmarks).

### how fast?

Compared to [gophersat](https://github.com/crillab/gophersat) (a Go CDCL solver) and [MiniSat](https://github.com/niklasso/minisat) 2.2 (the classic C++ one, run with `-no-pre` since loki doesn't preprocess either) on my not-very-fast machine, median of 10 runs, one solve at a time:

| benchmark set | loki | gophersat | MiniSat |
|---|---|---|---|
| bmc (13 hardware verification files) | 4.6 s | 10.7 s | 2.5 s |
| uuf250 (5 hard random Unsat files) | 8.4 s | 19.3 s | 15.0 s |
| qg (3 quasigroup files) | 3.3 s | 6.8 s | 3.3 s |

Clause minimization made loki about 18% faster overall (22.5 s → 18.4 s for all 21 files), and the clause arena took another ~16% off on top of that. loki ties MiniSat on qg now, but bmc is still where MiniSat leaves me in the dust.


## using it

You need [Odin](https://odin-lang.org/) `dev-2026-12` and [zig](https://ziglang.org) (0.17), which does every C compile and link: Odin links through `scripts/zig-cc`, cgo and the C tests use it as `CC`. The scripts set that up themselves (`scripts/env.sh`); by hand, point Odin at it once:

```sh
export ODIN_CLANG_PATH=$PWD/scripts/zig-cc
```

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

For coverage objectives, try the opt-in optimization profile:

```sh
./loki --format gophersat --opt-profile coverage --seed 0 --time-limit 25 objective.opb
```

The coverage profile enables presolve, level-2 linearization, a full root LP, LP-guided Boolean decisions, and up to two work units of exact repair for eligible one-unit gaps. `--opt-profile default` selects the usual search. `--seed` selects the neighbourhood search seed and defaults to 0. Both options require an OPB objective.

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

### Optimization options

| C | Go | Python | Effect |
|---|---|---|---|
| `LOKI_INITIAL_COEFFICIENTS` | `InitialCoefficients` | `initial_search="coefficients"` | Favor large objective terms |
| `LOKI_INITIAL_RELAXATION` | `InitialRelaxation` | `initial_search="relaxation"` | Try LP values first |
| `LOKI_INITIAL_SELECTIVE` | `InitialSelective` | `initial_search="selective"` | Use LP guidance selectively |
| `LOKI_PROFILE_FULL_ROOT` | `ProfileFullRoot` | `profile="full_root"` | Presolve and a full root LP |
| `LOKI_PROFILE_ADAPTIVE` | `ProfileAdaptive` | `profile="adaptive"` | Guided search and short neighborhoods on the final goal |
| `LOKI_PROFILE_BOUNDS` | `ProfileBounds` | `profile="bounds"` | Adaptive search with stronger LP bounds for weighted Boolean and ranked goals |
| `LOKI_PROFILE_PARTITION` | `ProfilePartition` | `profile="partition"` | Bounds plus a first-priority probe for disjoint choices in ranked goals |
| `LOKI_PROFILE_BRANCH` | `ProfileBranch` | `profile="branch"` | Partition plus LP branching on a weighted final Boolean goal |

Once earlier goals are proved, read the last ranked cost’s lower bound with `loki_final_bound`, `m.FinalBound()` or `m.final_bound()`.

Read optimization statistics with `loki_get_search_stats`, `m.SearchStats()` or `m.search_stats()`.
Check the solution count before reading the first objective.

### from C and Python

loki builds as a shared library with a C API, so other languages can use it too:

```sh
scripts/test_c.sh # builds build/libloki.so and runs the C tests
```

From C, include `include/loki.h` and link with `-lloki`. Every function checks its arguments and returns an error code instead of crashing your program; `loki_last_error(m)` says what went wrong.

Everything the CLI's flags do is there too, plus a few things the CLI can't do:

- **limits and stopping**: `loki_solve_opts`, `loki_minimize_opts` and friends take a `loki_options` (start from `LOKI_OPTIONS_INIT`): a time limit, deterministic work, conflicts, the seed, the optimization profile, initial search guidance, and a `loki_stop` flag another thread can set. A stopped optimization keeps its best solution; `loki_optimal` and `loki_objective_bound` say how good it is, and `loki_first_solution_time` and `loki_solution_count` how soon it found a solution and how many better ones followed (the CLI's `o` lines).
- **why is it Unsat?**: `loki_begin_rule` / `loki_end_rule` name groups of constraints, and `loki_broken_rule` names the ones that clash. `loki_solve_assuming` tries assumptions, and `loki_failed` says which ones are to blame. A model keeps its solver between solves while it doesn't change, so what it learned carries over.
- **hints**: `loki_add_hint` and `loki_add_int_hint`, say last week's roster.
- **ranked goals**: `loki_minimize_lex` minimizes several goals in priority order.
- **integer modeling helpers** (v0.8.0): `loki_add_max_equality(m, target, vars, n)`, `loki_add_min_equality(m, target, vars, n)`, and `loki_add_abs_equality(m, target, x)` constrain a target integer variable. `loki_add_mixed_linear(m, lits, weights, n_lits, vars, coefs, n_vars, op, k)` compares the weights of true literals plus the weighted integer terms with `k`. Pass `NULL` for unit weights or coefficients. All four helpers honor an enclosing rule.

From Python there's no compiler involved: `python/loki.py` loads the library with `ctypes`.

!!! __Important__ !!!
...I need to actually package this up to make it easier to get via uv/pip but this will work as a placeholder for now.

```python
from loki import Model, Result

with Model() as m:
    a, b = m.new_bool(), m.new_bool()
    m.add_clause([a, b])
    m.add_clause([-a])
    if m.solve() == Result.SAT:
        print(m.value(a), m.value(b))  # False True
```

Limits are keyword arguments (`m.minimize(lits, time_limit=25, profile="coverage")`), and a `Stop()` passed as `stop=` ends a solve from another thread. There's `solve(assumptions)` with `failed`, `with m.rule("name"):` with `broken_rules()`, `add_hint`, and `minimize_lex([Goal(...), ...])`. After an optimization, `first_solution_time()` and `solution_count()` say how soon it found a solution and how many it found.

Use `m.add_max_equality(target, int_vars)`, `m.add_min_equality(target, int_vars)`, or `m.add_abs_equality(target, x)` for integer equalities. To count two Boolean literals into an integer variable `count`, use `m.add_mixed_linear([a, b], [count], "==", 0, coefs=[-1])`. Omitted weights and coefficients default to 1.

```sh
python3 python/examples/sudoku.py
python3 python/examples/nqueens.py 30
```

### from Go

The Go package in `go/` links a static `libloki.a` straight into your program through cgo, so there's no shared library to ship alongside it. The archives for linux/amd64 and linux/arm64 are committed in `go/lib` (with the header in `go/include`), so you don't need Odin, only a C compiler for cgo:

```sh
go get github.com/akthe-at/loki/go
```

They're rebuilt by `scripts/build_go_lib.sh` after any change to the Odin code or `loki.h`; the build is reproducible, and `scripts/test_go.sh` fails if the committed ones are out of date. The Go module lives in a subfolder, so its versions are tags like `go/v0.2.0`.

```go
m := loki.NewModel()
defer m.Close()
a, _ := m.NewBool()
b, _ := m.NewBool()
_ = m.AddClause(a, b) // a or b
```

Limits, the optimization profile and cancellation go through a context and `Options`, like the CLI's flags. A limit or a done context ends an optimization with the best solution so far:

```go
ctx, cancel := context.WithTimeout(ctx, 25*time.Second)
defer cancel()
r, err := m.MinimizeContext(ctx, loki.Goal{Lits: missed}, &loki.Options{Profile: loki.ProfileCoverage})
// r == loki.Sat: ObjectiveValue is the best cost found, Optimal says whether
// it's proven, ObjectiveBound how low it could still go, FirstSolutionTime
// how soon a solution turned up and SolutionCount how many did.
```

For a schedule retry, pass the old Boolean assignments to `m.AddHint` in the order you want tried. Use `opts := &loki.Options{PrioritizeHints: true}` with `m.SolveContext(ctx, opts)` or an optimization call. To require manual edits for one solve, use `m.SolveAssuming(ctx, edits, opts)`. Permanent edits belong in constraints.

Priority ends at the first conflict or solution. A repeated satisfaction call on an unchanged model keeps saved values from the prior search. Enabling priority alone does not restore the original hint values. Integer hints and default ordering are unchanged when the option is off.

The rest of the C API is there too: `Rule` / `BrokenRules` and `SolveAssuming` / `Failed` to find out why a model is Unsat, `AddHint` and `AddIntHint`, and `MinimizeLex` for goals in priority order.

Use `m.AddMaxEquality(target, xs)`, `m.AddMinEquality(target, xs)`, or `m.AddAbsEquality(target, x)` for integer equalities. `m.AddMixedLinear([]loki.Lit{a, b}, nil, []loki.IntVar{count}, []int64{-1}, loki.Eq, 0)` sets `count` to the number of true literals in `a, b`. Nil weights and coefficients default to 1.

With [zig](https://ziglang.org) as the C compiler you get one static musl binary that runs on Alpine or in a `FROM scratch` image:

```sh
CGO_ENABLED=1 CC="zig cc -target x86_64-linux-musl" \
  go build -ldflags '-linkmode external -extldflags -static' ./examples/nqueens
```

### Distinct values and sequences

| Constraint | C | Go | Python |
|---|---|---|---|
| Pairwise distinct integers | `loki_add_all_different` | `AddAllDifferent` | `add_all_different` |
| Accepted integer sequence | `loki_add_automaton` | `AddAutomaton` | `add_automaton` |

Both constraints honor named rules. Use small finite domains for distinct values because Loki enumerates their values. Repeating a variable in that constraint makes it infeasible.

An automaton reads one integer per step. Each transition gives the source state, signed 64-bit input value and destination state. Use `loki_transition` in C, `loki.Transition` in Go or a triple in Python. State numbers start at zero. Any path ending in an accepting state suffices. An empty sequence succeeds exactly when the start state is accepting.

For example, assign three distinct jobs numbered 0 through 2. State 0 allows any job. State 1 follows job 2 and forbids job 0 immediately afterward.

```python
from loki import Model, Result

with Model() as m:
    jobs = [m.new_int(0, 2) for _ in range(3)]
    m.add_all_different(jobs)
    edges = [(0, 0, 0), (0, 1, 0), (0, 2, 1), (1, 1, 0), (1, 2, 1)]
    m.add_automaton(jobs, state_count=2, start=0, accepting=[0, 1], transitions=edges)
    if m.solve() == Result.SAT:
        print([m.int_value(x) for x in jobs])
```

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

In Odin, `loki.add_hint(&m, x, true)` suggests a value. Set `search.prioritize_hints = true` to also try hinted Booleans in caller order after propagation and assumptions. The first mention sets the position and the last sets the initial phase. Saved phases, integer channels and explicit LP guidance still apply. Priority ends at the first conflict or solution and stays off for later objectives and LNS. Each `model_solver_solve` call starts a new pass with the solver’s current phases.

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

Use `add_max_equality`, `add_min_equality`, or `add_abs_equality` to tie a new integer to the maximum, minimum, or absolute value of other integers. You can then optimize that integer. For example, if `nights` holds the number of nights each doctor works, you can minimize the largest workload.

```odin
most := loki.new_int_var(&m, 0, 28)
loki.add_max_equality(&m, most, nights)
result, best, solution := loki.model_minimize(&m, {vars = {most}})
defer delete(solution)
```

These three constraints use native propagation by default. For example, the solver can cap the largest workload as soon as it knows each doctor's upper bound. Build with `-define:LOKI_NATIVE_LIN_MAX=false` to compare with the encoding based on linear constraints and Boolean literals.

`add_mixed_linear` sums literals and integers in one constraint. For example, it can set `nights[d]` equal to the number of shifts assigned to doctor `d`.

There are a few bigger ones in `examples/`:

```sh
odin run examples/sudoku
odin run examples/nqueens -- 8
odin run examples/roster
odin run examples/nights -- 4   # 2 doctors, 7 nights, at most 4 each (try 3: Unsat, and it says which rules clash)
odin run examples/fairness -o:speed # 4 doctors, 28 nights (try -- --targets for individual workload targets)
odin run examples/makespan      # minimize the latest completion time across two chains of jobs
odin run examples/assignment    # assign distinct eligible workers to simultaneous jobs
odin run examples/stations      # cheapest set of fire stations that reaches every town
odin run examples/year -o:speed # 40 doctors, a whole year of shifts (add -- --counter to see the old way)
odin run examples/knapsack      # load a van for the most money: integer amounts, a roof box you can rent (try -- --random 10 --seed 3)
```

### tests and benchmarks

The [three-site ED benchmark](benchmarks/roster/README.md#three-site-ed) compares Loki and CP-SAT on 26 weeks of synthetic staffing for 70 physicians.

```sh
odin test . -define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true     # internals
odin test tests -define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true # public API

scripts/fetch_bench.sh            # download the SATLIB random sets into bench/
scripts/fetch_bench.sh structured # and the structured ones (bmc, qg, ...)
scripts/bench.sh                  # run them all and check every answer
scripts/test_c.sh                 # test the c api
scripts/test_python.sh            # test the python bindings
scripts/test_go.sh                # the Go binding, and a static musl build with zig
scripts/build_go_lib.sh           # rebuild go/lib and go/include after a change
```

The two `odin test` lines need `ODIN_CLANG_PATH` set (see [using it](#using-it)); the scripts set it themselves.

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
- [x] a C API, so it can be used from other languages
- [ ] make LP guidance selective by using it when the relaxation covers enough of the model and has a usable value for the selected variable
- [ ] improve root row selection and cut selection to reduce time to a verified optimum on hard optimization models

My overall performance goal is to try and get something nearly on par with CP-SAT. Compare time to the first feasible solution and to a verified optimum across seeds and model families. Because of this...for now...we will keep `.Capped` as the default root policy and `lp_phase` off while testing whether stronger LP search improves those results reliably.

I've got a couple real-world use cases for this at work and in personal projects that I want an alternative to CP-SAT to use with.

Currently, in my head...the plan is for this to be a general library other people can use too, not just from Odin: eventually from Python, R, Go (no cgo way?), and maybe others but I know I would use it from those languages at least.

## license

zlib licensed, see [LICENSE](LICENSE).
