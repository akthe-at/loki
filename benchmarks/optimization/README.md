# Boolean optimization

How long does it take to find a good answer? How much longer does it take to
prove it? This benchmark gives Loki and OR-Tools CP-SAT the same problem,
including its objective, and checks every answer independently.

## Run it

From the repository root, use the usual Odin and Zig setup plus
[uv](https://docs.astral.sh/uv/). To use an existing Python environment with
OR-Tools 9.15.6755, set `BENCH_PYTHON` to its interpreter.

```sh
scripts/optimization-bench.sh smoke build/opt-smoke --trace --reference-ms 3000
scripts/optimization-bench.sh replay build/opt-smoke
python3 -m unittest discover -s benchmarks/optimization
```

The smoke test needs no problem downloads. Replay uses the Python standard
library and the same input files. It checks the saved answers and regenerates
the reports without running the solvers. Use a new output directory for each
experiment.

For a longer comparison on Linux, choose an available core and run one
experiment at a time. The first public run needs `--fetch`. Downloads go to
`bench/optimization/inputs` and are checked against [sources.txt](sources.txt)
on every run. All results stay under the directory you specify.

```sh
taskset -c 2 scripts/optimization-bench.sh regression build/opt-regression --reference-ms 30000
taskset -c 2 scripts/optimization-bench.sh controls build/opt-controls --budgets 12 100 1000
taskset -c 2 scripts/optimization-bench.sh development build/opt-dev --fetch \
    --budgets 12 100 1000 --extend-ms 10000 --reference-ms 30000
```

Use `--only '^assignment/'` to focus on a family. Keep `holdout` for the final
comparison after choosing a candidate and writing down the decision rule.
It has its own files to fetch.

For a second source of single-capacity problems, reserve the `knapsack`
suite too. Its six downloads have a separate [manifest](knapsack.txt).

```sh
taskset -c 2 scripts/optimization-bench.sh knapsack build/opt-knapsack --fetch
```

## What's in each suite

| Suite | Models | Contents |
| --- | ---: | --- |
| smoke | 13 | Seven tiny models and one example from each regression family |
| regression | 120 | Six generated families used for v0.10.0, seeds 510001 through 510020 |
| controls | 36 | Tiny models, infeasibility, LP size boundaries, coupled sums and integer variables |
| development | 81 | Assignment, covering, knapsacks, auction packing and weighted MaxCut |
| holdout | 86 | Additional assignment and covering problems, other knapsacks, auction families, DIMACS MaxCut and quasigroup completion |
| knapsack | 300 | Ten families of single-capacity knapsacks, with 10 to 150 items |

The two signed regression families have a planted witness. The other four
use a penalty variable for each soft clause. One also has hard implications
and signed costs. Regression uses the linear modeling API. The old OPB
driver recognized some positive inequalities as clauses, so search order
can differ even when the objective and feasible set agree.

Public input selection is deterministic and independent of solve results.

* [OR-Library assignment](https://people.brunel.ac.uk/~mastjjb/jeb/orlib/gapinfo.html)
  uses all five maximization problems per file, gap1–4 for development and
  gap5–6 for holdout. [Covering](https://people.brunel.ac.uk/~mastjjb/jeb/orlib/scpinfo.html)
  uses scp41–43 and scp44–46 respectively, with optimal costs from
  [Table 7 of the 2024 set covering study](https://www.dipmat2.unisa.it/people/carrabs/www/pdf/2024_SCP-CS_GRASP.pdf#page=15).
  These are within-family comparisons.
  [Multidimensional knapsack](https://people.brunel.ac.uk/~mastjjb/jeb/orlib/mknapinfo.html)
  uses mknap1, then problems 1, 11 and 21 from mknapcb1.
* [KPLIB by likr](https://github.com/likr/kplib/tree/c5bea0df8169749caaba5ce7dfcf21437aa1ca5c)
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)) supplies the
  first five 50- and 100-item problems at range 1000 in classes 00 and 02.
  Classes 05 and 06 and the [Xiang collection](https://github.com/dnlfm/knapsack-01-instances/tree/bfab27c480c51116dbf01366036ba2fd648e2660/xiang_instances_01_KP)
  are held out.
* [MaxSAT Library](https://www.cs.toronto.edu/maxsat-lib/maxsat-instances/)
  supplies weighted WCNF. In filename order, take two path auctions per bid
  count, four random MaxCut instances and all five spin glasses. Hold out one
  region and one scheduling auction per bid count, five DIMACS graphs and
  one quasigroup per order.
* Aled Williams' [0/1 Knapsack Benchmark Dataset, version 1.0.0](https://doi.org/10.5281/zenodo.21976185)
  supplies replicates 1–5 in each family at sizes 10, 30, 50, 75, 100 and
  150. Only capacities, weights and profits enter the models. The checker
  uses the published optimal scores. The solution files stay unopened.

For a soft unit clause the penalty goes directly into the objective, including
the constant for a positive literal. For each longer soft clause, both
directions of the penalty equivalence are enforced. Even an interrupted
solution must score exactly as it does on the original clauses. Divide an
integer score or bound by the model's `scale` to recover decimal source units.

## Reading a run

Four arms run with one worker, seed 1, no hints and three repetitions. The
starting arm rotates by model and repetition. `default` and `binary-auto` use
Loki's regular and opt-in search. `cp-sat` uses the same linear rows.
`cp-native` uses Boolean disjunctions, at-most-one and exactly-one constraints
where equivalent. All use the same solver wall limit, including presolve
and initialization. A deadline can overrun slightly. If any arm misses a
proof at the longest regular deadline, `--extend-ms` reruns every arm for
that instance with the longer limit.

* `manifest.json` records versions, library hashes, arms and run settings.
  `trials.jsonl` retains model hashes, every status, witness, score, bound,
  search route, counters and times. Routes ending in `/lp-variables` or
  `/lp-rows` show where LP workspace limits caused ordinary search to run.
* `summary.csv` counts proofs, hits and unknowns per family and deadline.
  Proofs include infeasibility. Hits include unproved solutions with a
  known optimal score. Check the number with a reference before comparing
  hits. Setup includes model construction. Total time includes setup, solve
  and extracting the answer, excluding file I/O and validation.
* `instances.csv` gives medians for each distinct model, arm and deadline.
  A score or bound uses the trials that returned one. A blank means unavailable.
  The first solution and first attainment of the final optimal score are
  easiest to compare in a separate run with `--trace`. This enables callbacks
  in both backends. Without it, only Loki records first solution time.
* `pairs.csv` gives wins, ties, losses and missing comparisons for the left
  arm. Compare proof and unknown counts across repetitions, then median
  scores and bounds in the appropriate direction. Each model gets one vote.
  The p95 times use per-model median solve times on models both arms proved
  in every repetition.

The checker enumerates up to 65,536 assignments, including integer domains,
and uses published optima where available. `--reference-ms` runs a separate
native CP-SAT solve for remaining models. This is a cross-check for Loki.
It uses the same engine as the timed CP-SAT arms. A reference timeout
leaves proof claims unverified. Missing references never count as hits.
Every bound must admit all known feasible scores, even those from other
arms or deadlines. An early CP-SAT unknown with a zero bound is recorded as
missing because the response can leave that field unset. A bad witness,
contradictory proof or incomplete run fails validation.

To compare with an earlier build of the same adapter, keep its shared library
and include `base-default` or `base-auto` in the run. The private
`LOKI_PB_PROFILE` build flag records routes. Omit it when building a control
to measure the cost of that instrumentation.

```sh
scripts/optimization-bench.sh development build/opt-candidate \
    --baseline build/opt-dev/adapter.so \
    --arms base-default base-auto default binary-auto cp-sat cp-native
```
