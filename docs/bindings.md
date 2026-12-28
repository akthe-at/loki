# Using Loki from C, Python and Go

## C

If you need to build `libloki.so`, run the following script from the repository root with [Odin and Zig installed](../README.md#use-it-in-a-project).

```sh
scripts/test_c.sh # builds build/libloki.so and runs the C tests
```

Include [loki.h](../include/loki.h) and link with `-lloki`. Check `loki_last_error(m)` for details when a call fails.

Initialize `loki_options` with `LOKI_OPTIONS_INIT`. Pass it to `loki_solve_opts` or `loki_minimize_opts` to set limits, a seed or a search profile. Another thread can signal a `loki_stop` to cancel the search.

| Task | Functions |
| --- | --- |
| Check the best solution and its bound | `loki_optimal`, `loki_objective_bound` |
| Track improvements | `loki_first_solution_time`, `loki_solution_count` |
| Name constraints and find conflicts | `loki_begin_rule`, `loki_end_rule`, `loki_broken_rule` |
| Try temporary assumptions | `loki_solve_assuming`, `loki_failed` |
| Suggest starting values | `loki_add_hint`, `loki_add_int_hint` |
| Minimize goals in priority order | `loki_minimize_lex` |

An unchanged model keeps what the solver learned between calls. This is handy when trying several sets of assumptions.

Use `loki_add_max_equality`, `loki_add_min_equality` and `loki_add_abs_equality` to constrain a target integer. `loki_add_mixed_linear` combines weighted literals and integers in one constraint. Pass `NULL` for unit weights or coefficients. All four functions honor an enclosing rule.

## Python

The [Python binding](../python/loki.py) uses `ctypes`. From the repository root, run the first command with Odin and Zig to build and test the library. Skip it if you already have `libloki.so`.

```sh
scripts/test_python.sh
export PYTHONPATH="$PWD/python${PYTHONPATH:+:$PYTHONPATH}"
```

By default the binding loads `build/libloki.so`. Set `LOKI_LIBRARY` to use a different build.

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

## Go

The [Go package](../go) links a static `libloki.a` straight into your program through cgo, so there's no shared library to ship alongside it. The archives for linux/amd64 and linux/arm64 are committed in `go/lib` (with the header in `go/include`), so you only need Go and a C compiler on those platforms.

```sh
go get github.com/akthe-at/loki/go
```

Try `go -C go run ./examples/nqueens 8` from the repository root. The [complete example](../go/examples/nqueens/main.go) checks each placement independently.

If you change the Odin code or `loki.h`, rebuild the archives with `scripts/build_go_lib.sh`. The Go tests in `scripts/test_go.sh` check that the archives are up to date. Both scripts require Odin and Zig. Module tags use the `go/` prefix.

```go
m := loki.NewModel()
defer m.Close()
a, _ := m.NewBool()
b, _ := m.NewBool()
_ = m.AddClause(a, b) // a or b
```

Limits, the optimization profile and cancellation go through a context and `Options`, like the CLI's flags. When a limit expires or the context is canceled, the solver keeps the best solution found so far.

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

Use `Rule` and `BrokenRules` to identify conflicting constraints, or `SolveAssuming` and `Failed` to check assumptions. Use `MinimizeLex` for goals in priority order.

Use `m.AddMaxEquality(target, xs)`, `m.AddMinEquality(target, xs)`, or `m.AddAbsEquality(target, x)` for integer equalities. `m.AddMixedLinear([]loki.Lit{a, b}, nil, []loki.IntVar{count}, []int64{-1}, loki.Eq, 0)` sets `count` to the number of true literals in `a, b`. Nil weights and coefficients default to 1.

To build a static musl binary for Alpine or a `FROM scratch` image, run this from `go/` with [Zig](https://ziglang.org).

```sh
CGO_ENABLED=1 CC="zig cc -target x86_64-linux-musl" \
  go build -ldflags '-linkmode external -extldflags -static' ./examples/nqueens
```

## Distinct values and sequences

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

## Optimization options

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
| `LOKI_PROFILE_BINARY_TREE` | `ProfileBinaryTree` | `profile="binary_tree"` | Opt-in LP tree with integer slack branching |
| `LOKI_PROFILE_BINARY_AUTO` | `ProfileBinaryAuto` | `profile="binary_auto"` | Choose dynamic programming, capacity bounds, SAT search or LP branching by constraint structure |

For a single Boolean objective you can try `./loki --opt-profile binary-auto --time-limit 1 problem.opb` or set `loki.Search{binary_search = .Auto}` in Odin. The same selector runs through all four APIs. Its rules are experimental.

- Independent weighted sums can use exact dynamic programming. Each variable belongs to at most one sum. Upper and lower bounds can share a table when their normalized terms match. This path considers up to 4,096 variables and rows, with a total budget of two million table entries.
- Some models require one choice from each group, with each alternative consuming space in one bin. Loki can bound these models by solving a small knapsack for each bin, then branch on the choices. Use a linear equality for each group or `add_exactly_one` for groups of up to ten. The search recognizes up to 64 groups, 16 alternatives per group and 16 bins. It requires small normalized capacities and no additional constraints.
- Mixed-polarity disjunctions use watched clauses and CDCL. This includes unit-weight linear rows equivalent to disjunctions. After each improvement the solver tightens one Boolean objective bound at the root. It keeps learned clauses, tries lower-cost values first and honors explicit hints. For weighted MaxSAT, a literal that occurs in just one clause and costs points when true can act as a penalty. Loki tries up to 12 improving variable flips per incumbent and updates only the affected penalties. Each candidate is checked against the original model before it can tighten the cutoff. The pass uses the same wall limit as CDCL. This path runs without LP or large neighborhood search.
- If every variable has a direction that can only help feasibility, the LP tree uses Boolean branching, a greedy start and feasible rounding. On pairwise conflicts it can replace all edges with equivalent at-most-one groups. Other eligible models use integer slack branching.

The LP tree fits 128 Boolean variables and 256 normalized rows after grouping. Conflict grouping considers up to 128 variables and 4,096 input rows. The mixed-clause path considers up to 4,096 variables and 4,096 input rows. Use `--opt-profile binary-tree` or `.Tree` for the original slack tree. Tree proofs rely on integer certificates and exhaustive branching. A heuristic candidate must satisfy the original formula.

Both binary profiles support hints, a wall limit and cancellation. Set a wall limit on difficult models. Deterministic work or conflict limits, explicit initial guidance or hint priority, ranked goals, rules, guarded rows, integer variables and unsupported inputs use ordinary search. The default profile is unchanged.

Once earlier goals are proved, read the last ranked cost’s lower bound with `loki_final_bound`, `m.FinalBound()` or `m.final_bound()`.

Read optimization statistics with `loki_get_search_stats`, `m.SearchStats()` or `m.search_stats()`.
Check the solution count before reading the first objective.
