# Loki

Loki is a constraint solver written in Odin. Give it a set of rules and it can find a solution, optimize it, or tell you which rules clash.

Howdy! I started this project to learn Odin and figure out how SAT solvers work. I mostly write Go, Python, R and SQL, so I figured I'd throw manual memory management into the mix while I was at it.

I'm working toward a general-purpose CP-SAT solver. A couple of the problems I want to solve involve scheduling, which explains all the doctors in the examples.

**Loki is still experimental.** The API can change.

## Try it

I use [Odin `dev-2026-12a`](https://github.com/odin-lang/Odin/releases/tag/dev-2026-12a). The release reports `dev-2026-12-nightly:0cb00f8` when you run `odin version`. Odin alone is enough for the examples and the CLI. Try this from the repository root.

```sh
odin run examples/nights -- 4
```

[Two doctors need to cover seven nights](examples/nights/main.odin). With a limit of four nights each, Loki finds a schedule. An `X` means the doctor works that night.

```text
result: Sat
  A: X X X X . . .
  B: . . . . X X X
```

Try `odin run examples/nights -- 3`. Now the doctors can cover only six nights between them. Loki prints `Unsat` and lists the rules that clash.

## Use it in a project

| Language | Getting started |
| --- | --- |
| [Odin](docs/modeling.md) | Import the `loki` folder. The guide walks through ordering a pizza on a budget. |
| [Go](docs/bindings.md#go) | Run `go get github.com/akthe-at/loki/go`. On Linux amd64 and arm64 the static library is included, so you just need Go and a C compiler for cgo. |
| [Python](docs/bindings.md#python) | Run `scripts/test_python.sh` to build the shared library, then set `PYTHONPATH=python` from the repository root. |
| [C](docs/bindings.md#c) | Run `scripts/test_c.sh`, include [loki.h](include/loki.h) and link with `-lloki`. |

**When do I need Zig?** The binding tests and benchmark scripts use [Zig](https://ziglang.org/) 0.17 as the C compiler and linker. You'll also need Zig to rebuild the Go archives. If you already have `libloki.so`, you can use it from C or Python without Zig.

Models can mix Boolean and integer variables. You can write clauses and weighted sums, require [distinct values or a particular sequence](docs/bindings.md#distinct-values-and-sequences), and optimize several goals in priority order.

If you already have a solution, pass it in as a hint. Set a time limit and Loki will return the best solution it found, if any, along with a bound on how much better it could get. See [optimization options](docs/bindings.md#optimization-options) for the available search profiles.

Already have a schedule? See [roster repair in Python, Go and C](docs/roster.md) for how to improve shift preferences while keeping workload and rest limits.

You can run the rest of the [examples](examples) from the same shell.

```sh
odin run examples/sudoku
odin run examples/knapsack          # pack a van and decide whether to rent a roof box
odin run examples/makespan          # finish two chains of jobs as early as possible
odin run examples/fairness -o:speed # split 28 nights among four doctors
```

## Command line

If you already have a DIMACS CNF or OPB file, you can skip the modeling API.

```sh
odin build cmd/loki -o:speed -out:loki
./loki tests/data/test.cnf
```

By default Loki checks the answer against the input and prints solver statistics. Use `--format competition` for competition output or `--format gophersat` for compatibility with [gophersat](https://github.com/crillab/gophersat).

```sh
./loki --time-limit 2 problem.cnf      # wall time in seconds
./loki --max-conflicts 100000 problem.cnf
./loki --max-work 10 problem.opb       # deterministic work limit
./loki --opt-profile coverage --seed 0 objective.opb
```

An OPB file with a `min:` line asks Loki to minimize a cost. Each improvement prints `o <cost>`. `OPTIMUM FOUND` means Loki proved that nothing cheaper exists. If you press Ctrl-C or hit a limit first, `SATISFIABLE` means you have a solution but the proof is still open. `Unknown` means the search stopped without an answer.

The optional `coverage` profile uses presolve, a full root LP and LP-guided decisions. Both `--opt-profile` and `--seed` require an OPB objective.

## Benchmarks

I'm interested in how long it takes to find a usable answer and how much longer it takes to prove it's the best one. The [three-site emergency department benchmark](benchmarks/roster/README.md#three-site-ed) compares Loki and OR-Tools CP-SAT on 26 weeks of shifts for 70 physicians.

The [Boolean optimization benchmark](benchmarks/optimization/README.md) compares default Loki, `binary-auto` and two CP-SAT encodings on the same problems. It checks each solution and reports how often each solver proves the optimum.

For plain SAT, I built Loki from [`28c4687`](https://github.com/akthe-at/loki/commit/28c46875f406f5ff6ad471367920df34db9cbbd1), four commits after `v0.9.0`. I ran all four solvers on the same 21 SATLIB files, one solve at a time on a single core of an Intel i5-1135G7. Each row shows the median time to finish that set over ten runs, including startup and file I/O.

| SAT set | Loki | CP-SAT 9.15.6755 | gophersat 1.4.0 | [MiniSat](https://github.com/niklasso/minisat) 2.2.1 |
| --- | ---: | ---: | ---: | ---: |
| bmc (13 hardware verification files) | 5.9 s | 55.3 s | 14.8 s | 2.8 s |
| uuf250 (5 random unsatisfiable files) | 8.9 s | 17.4 s | 22.1 s | 15.4 s |
| qg (3 quasigroup files) | 3.7 s | 9.7 s | 8.2 s | 3.7 s |

The [comparison script](benchmarks/sat/compare.py) rotates solver order, runs OR-Tools' `sat_runner` with one worker and passes `-no-pre` to MiniSat. All four solvers agreed on every file. The script checks each SAT assignment against the original clauses after timing stops.

## Running the tests

The first two commands use your usual Odin setup. The binding tests load [scripts/env.sh](scripts/env.sh) themselves and require Zig.

```sh
odin test . -define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true
odin test tests -define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true
scripts/test_c.sh
scripts/test_python.sh
scripts/test_go.sh
```

To run the SAT benchmarks, download the inputs into `bench/` first.

```sh
scripts/fetch_bench.sh
scripts/fetch_bench.sh structured
scripts/bench.sh
```

To rerun the four-way comparison on Linux, [build the CLI](#command-line) and put `sat_runner` from the OR-Tools C++ distribution, `gophersat` and `minisat` on your `PATH`. Pick an available CPU in place of `2` if needed.

```sh
scripts/fetch_bench.sh bmc uuf250-1065 qg
taskset -c 2 python3 benchmarks/sat/compare.py
```

## License

[zlib](LICENSE)
