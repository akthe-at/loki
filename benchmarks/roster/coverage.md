# Coverage, fairness and proof

For these synthetic cases, keep default search. It proved both 480-slot
optima on the first roster. At one second, the coverage profile was one
assignment short in six of six trials. The profile remains available.

## Reproduce

From the root with the [roster prerequisites](README.md), use fresh directories.
Both suites below skip private fixtures.

```sh
scripts/roster-bench.sh coverage build/coverage
scripts/roster-bench.sh replay build/coverage
scripts/roster-bench.sh synthetic build/control
python3 benchmarks/roster/compare.py bench/roster/baseline.jsonl build/control/trials.jsonl
source scripts/env.sh
export ZIG_GLOBAL_CACHE_DIR="$PWD/build/zig-cache"
odin test benchmarks/roster -define:LOKI_CHECK=true -define:ODIN_TEST_FAIL_ON_BAD_MEMORY=true -define:ODIN_TEST_FANCY=false
odin build examples/fairness -o:speed -out:build/fairness
build/fairness --progress
build/fairness --progress --at-most-one
build/fairness --progress --strengthen
build/fairness --progress --strengthen --at-most-one
build/fairness --progress --targets
```

The coverage suite runs 104 trials. See report.md for each result, events.json
for improvements and the numbered JSON witnesses for vacancy IDs, loads,
individual target misses and violated preferences. First trials stop at a
callback and check the returned assignment offline. Full trials report the
first incumbent, last improvement and return time separately. Fixed
feasibility has only a return clock. The runner rejects mismatched input,
infeasible assignments, forged vectors, inconsistent proofs and replay drift.
Each manifest records the binary hash and ordered jobs. The split names
describe the Loki settings. CP-SAT uses its single-worker defaults with
the matched seed, objective, input, limit and any shared hint.

## Which schedule wins?

Three days each need one worker. An at-most-one row for each position
makes negative assignment count equivalent to vacancies minus three.
Eligibility, capacity, rest and unavailability are hard. C is unavailable
but stays in the population at zero. Minimize the following in order.

1. Negative coverage.
2. Either maximum load minus minimum load or maximum absolute error from
   targets A=1, B=2, C=0.
3. One penalty if A works the last day. Any remaining tie is acceptable.

The trace limits A to two shifts and allows B only on the first.
B/A/A has zero vacancies and spread two. B/A/open has one vacancy and
spread one. Both cost two with equal weights. Ordering the objectives
preserves the third shift despite the preference. In choice, B can work
any two days. In short, B is unavailable throughout.

| Case | Spread vector | Target vector |
|---|---|---|
| Trace | (−3, 2, 1) | (−3, 1, 1) |
| Choice | (−3, 2, 0) | (−3, 0, 0) |
| Short | (−2, 2, 0) | (−2, 2, 0) |

Both solvers proved all six vectors. The checker enumerates 64 candidate
rosters per case and recounts from original worker IDs. On choice, the first
Loki target vector was (−3, 1, 0) with a first bound of −3. Continuing
improved it to (−3, 0, 0). A zero coverage gap alone says nothing about
target quality. Loki builds a fresh model per process because
`model_minimize_lex` adds slack variables and constraints. It retains
proved costs with `assume_at_most`. CP-SAT fixes each proven value by
equality and shares a deadline across passes. The prefix counts completed
goals. The next zero-based index is active until the whole vector is proved.
The tiny runs check semantics. Callback overhead and the different number
of solver calls limit timing comparisons.

## Four doctors, 28 mandatory nights

Speed build, isolated runs with progress output and a ten-second cap.
Each witness passed an independent check for staffing, nights off, rest
and objective value. Times are milliseconds.

| Formulation | First cost @ ms | Best @ ms | Proof ms | Conflicts | Loki work |
|---|---|---|---:|---:|---:|
| Original spread | 11 @ 1.68 | 2 @ 14.50 | >10000 | 908253 | 12.811 |
| Original spread ≤ 1 | — | — | unknown at 10000 | 554445 | 16.059 |
| Strengthened spread | 11 @ 3.39 | 2 @ 11.77 | 11.82 | 7 | 0.0127 |
| Strengthened spread ≤ 1 | — | — | infeasible in 0.19 | 0 | 0.0000265 |
| Original target miss | 4 @ 4.12 | 1 @ 9.03 | 9.08 | 3 | 0.0101 |

Pair consecutive nights starting at zero. Each pair with an available night
allows at most one assignment per doctor. If a doctor's cap is c, the other
three must cover at least 28 − c, so three times the largest load is at
least 28 − c. D can work at most six. Someone must work at least eight.
The 8/7/7/6 witness therefore proves spread two. The four targets sum to
30, ruling out zero error. These redundant bounds apply only to the example
with mandatory coverage. The proof improvement is clear even though small
differences in discovery time need repetition.

## Diagnosing a missing slot

One worker per solver, serial alternating pairs on Linux x86-64, i5-1135G7,
Odin 709b1cf speed build, b6f1eb2 plus the lesson changes, Python 3.13.18
and external OR-Tools 9.15.6755. The two deterministic inputs have 120 days,
two sites and two shifts per site with five workers. A and C can work days,
B and D nights. On the tight input C, D and E cannot work either final
night and A is day-only. B can cover only one of these simultaneous slots.
This proves upper bounds 480 and 479, attained by the schedules above
with one final night omitted on tight.

Requiring all 480 positions directly gave feasible / infeasible in
1.01 / 0.73 ms for Loki and 88.26 / 13.35 ms for CP-SAT. Fixed trials
have no objective. Loki's `model_solver_solve` applies time, work, conflict
and stop limits from Search. It bypasses the optimization profile.

The next table pools six one-second optimizations per row, two fixtures
times seeds 1, 2 and 1 again. Score pairs are easy / tight. Other values
are medians except p95 (nearest rank, here the worst). CP-SAT here uses
the six references paired with Loki default. Work units differ by solver.

| Arm | Score | Proofs | First ms | Best ms | Proof median / p95 ms | Peak KiB | Conflicts | Work |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Loki default | 480 / 479 | 6 | 50.01 | 50.01 | 50.51 / 55.63 | 26544 | 0 | 0.1121 |
| Loki profile | 479 / 478 | 0 | 162.04 | 488.89 | >1000 / >1000 | 55894 | 6125 | 3.1856 |
| CP-SAT | 480 / 479 | 6 | 140.32 | 153.00 | 153.72 / 216.83 | 113740 | 0 | 0.02566 |

Median build / export / process ms were 2.42 / 0.45 / 54.48,
2.46 / 0.45 / 1007 and 56.59 / 1.28 / 530 respectively. Peak RSS includes
runtime and process overhead. Separate first-witness trials for Loki default
checked 480 and 479 at 49.15 and 49.11 ms. Profile checked 476 and 472 at
176.95 and 159.09 ms. CP-SAT paired with default checked 480 and 479 at
151.82 and 141.51 ms. Summarizing the six one-second pairs per configuration
by quality then proof, default tied CP-SAT six times and profile lost six.

### Change one profile setting

One observation per fixture at seed 1, one second. Entries show first → best
and proof time in ms. A dash means the deadline expired. The hint replays
the profile incumbent into both adapters. A hint only sets starting phases.

| Variant | Easy | Tight | Repair tries easy / tight |
|---|---|---|---|
| Profile | 476 → 479, — | 472 → 478, — | 1 / 1 |
| With hint | 473 → 479, — | 472 → 478, — | 1 / 1 |
| Presolve off | 396 → 443, — | 405 → 433, — | 0 / 0 |
| LP level 1 instead of 2 | 476 → 479, — | 457 → 479, 654 | 1 / 0 |
| Capped root | 480 → 480, 357 | 479 → 479, 388 | 0 / 0 |
| LP phases off | 480 → 480, 162 | 479 → 479, 172 | 0 / 0 |
| LNS off | 476 → 476, — | 472 → 472, — | 0 / 0 |
| Repair off | 476 → 480, 514 | 472 → 479, 660 | 0 / 0 |

The profile used presolve, level 2, full root, LP phases, LNS and a
repair budget of two work units. Only a single negative unit-weight
Boolean coverage goal without user integers, rules or a conflict limit
qualifies for repair. The one-slot gap triggers the attempt. LNS made
3 gains in 28 tries and 6 in 36. Disabling repair let it make one more
gain in each case within the deadline. Replaying the incumbent failed
to close the gap. No default change follows from two related cases.

Default loaded 994 and 1009 root LP rows with 5707 and 5698 waiting.
The profile loaded 1567 and 1562 after presolve with none waiting. Each
recorded one root LP call with certified propagation. The profile made
14131 and 17512 LP-guided choices. Capped root made zero, so it also
changed effective phase use. Only exact integer combinations in
`lp_derive` can justify LP propagation. An LP value can suggest a branch.

At first stop, 1, 10 and 60 seconds, the profile upper bounds were
480 / 479 in each independent trial. At 10 seconds it proved the optima
in 1247 / 1324 ms and at 60 seconds in 1267 / 1303 ms. These are return
bounds from separate runs, with no claim about intermediate values.
Here finding the last assignment dominated. Better neighborhoods could
help there. The original four-doctor stall required a stronger bound.

## Frozen controls

All 49 Loki pairs tied on quality and completion, including the first
trials. Every work count, conflict count and changed-shift count matched.
These 36 non-tiny optimizations per row include all caps and repeats.

| Run | Median first ms | Proof median / p95 ms | Max ms | Median peak KiB | Median conflicts | Median work |
|---|---:|---:|---:|---:|---:|---:|
| Frozen Loki | 0.934 | 1.109 / 4.563 | 4.708 | 20064 | 0 | 0.000839 |
| Current Loki | 0.813 | 0.997 / 3.941 | 3.945 | 19884 | 0 | 0.000839 |
| Frozen CP-SAT | 5.477 | 6.357 / 12.576 | 13.898 | 98738 | 0 | 0.000210 |
| Current CP-SAT | 3.769 | 4.381 / 7.714 | 8.391 | 99050 | 0 | 0.000210 |

The frozen tight tuning repeat spanned 3.93–4.71 ms and the new repeat
3.68–3.87 ms. Both solvers moved while deterministic counts stayed fixed.
Treat the small timing changes as noise or machine conditions. These
regular generated schedules cannot establish performance on private
fixtures, a realistic month, or an unseen holdout.

The assignment example passed and knapsack matched brute force at 359
and 1875 (four products, seed 83). As a separate control, year seed 3
with minimum 25 solved in 2.407 s native, 2.565 s with full counters
and 2.582 s with minimum-only counters. This single repeat leaves the
[year comparison](../year/README.md) and its open 10/10 goal unchanged.
