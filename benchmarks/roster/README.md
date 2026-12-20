# Roster benchmark

See [Coverage, fairness and proof](coverage.md) for the synthetic-only controls, ordered objectives, 480-slot experiments and results.

Run from the repository root on Linux with the project Odin and Zig toolchain, Python 3.13 and uv. The wrapper uses OR-Tools 9.15.6755 through uv. Set BENCH_PYTHON to an existing interpreter with that package to skip uv. Use a fresh output directory each time.

```sh
scripts/roster-bench.sh tiny
scripts/roster-bench.sh champ-base build/champ-base
scripts/roster-bench.sh champ-productivity-wall build/adaptive
# Once per machine, if you do not already have a reference
scripts/roster-bench.sh baseline bench/roster/reference
cp -n bench/roster/reference/trials.jsonl bench/roster/baseline.jsonl

# After a solver change
scripts/roster-bench.sh baseline build/candidate
scripts/roster-bench.sh replay build/candidate
python3 benchmarks/roster/compare.py bench/roster/baseline.jsonl build/candidate/trials.jsonl
```

Open build/candidate/report.md for the paired results. The last command compares Loki with your saved synthetic results. A time ratio below 1 means the new run finished sooner. Check individual score losses first. Compare timings on the same machine with similar load. For a default change rerun the old build as a control, alternate order, and declare limits for coverage, churn and timing before looking at fresh holdout data. The published seeds are now regression fixtures.

## Three-site ED

`scripts/roster-bench.sh champ-ed build/ed` runs three frozen 26-week calendars with 70 synthetic physicians, 2,548 shifts and 22,386 hours across Site A, Site B and Site C. Each solver gets one worker and ten seconds per trial. Replay with `scripts/roster-bench.sh replay build/ed`.

Every shift needs one eligible, available physician. The synthetic limits are 12 hours of rest across sites, three starts per Monday–Sunday week, 40 shifts, 14 overnights and 12 weekend starts. Hours trials add 288–351 hours per person. Preference trials award one point for a preferred site and two for a preferred eight-hour start window.

Warm runs suggest the first 24 weeks of a greedy roster and number those choices first. All assignments remain free. The report compares preference scores against the full greedy roster. Feasibility times use solver return. Use `champ-ed-direct` to skip presolve and LP, or `champ-ed-smoke` for a one-second check.

- `champ-ed-starts` adds priority on the original IDs to the four controls crossing variable order with phase hints.
- `champ-ed-priority` compares Loki at equal work. Hours cases include 4, 12 and 24 weeks of hints, a shuffled ID mapping and a run replacing every tenth pick. Preference runs pair a separately checked first solution with a full search.
- `champ-ed-compare` gives Loki and matched and native CP-SAT the same ordinary-order preference model and hints for ten seconds. A separate direct comparison disables presolve and LP.
- `champ-ed-holdout` uses seeds 8101–8103, one second for hours and equal Loki work for preferences. These seeds are now regression fixtures.

### Workload and repair benchmarks

The fair start minimizes squared deviations outside individual target ranges for hours, shifts, nights and weekends. Targets account for leave and eligible shift lengths. Zero cost proves optimal fairness. Otherwise the preference model limits each deviation to its achieved value and reports fairness as unproved.

The repair benchmark starts from a checked zero-cost roster. Each targeted repair reopens up to eight shifts each for four physicians and fixes the rest. The six-second deadline includes roster construction. Replay checks proposed changes against the original roster rules. An optimal repair proves only that the selected jobs cannot do better with the other assignments fixed.

For the six-month, three-site ED benchmark, start with [`loki-priced`](#workload-prices-and-global-preference-certificates) when maximizing total preference after achieving zero workload penalty. This opt-in recipe needs the screening helper and OR-Tools GLOP. Compare with `loki-recover` and `loki-return` when reassignment counts matter. Keep the original `loki` arm as the unscreened fixed-budget control.

Keep generated results in `build/` and local notes in `bench/`. Build the adapter with `scripts/roster-bench.sh tiny` before running these commands.

```sh
py=$(uv run --no-project -p 3.13 --with ortools==9.15.6755 python -c 'import sys; print(sys.executable)')
"$py" benchmarks/roster/workload_bench.py build/workload 9301 --modes fair
"$py" benchmarks/roster/workload_report.py build/workload > build/workload.csv
"$py" benchmarks/roster/trade_bench.py build/repairs 9301 --batch --arms whole loki matched native
"$py" benchmarks/roster/trade_report.py build/repairs > build/repairs.csv
```

### Screening targeted repairs

The opt-in `loki-bound`, `matched-bound` and `native-bound` arms use the same sampling, model, hints and solve cap as their unscreened counterparts. They support up to four physicians and 32 released shifts. Build the private benchmark helper separately. The original arms work without it.

```sh
source scripts/env.sh
export ZIG_GLOBAL_CACHE_DIR="$PWD/build/zig-cache"
scripts/roster-bench.sh tiny build/screen-tiny
odin build benchmarks/roster/screen -build-mode:dll -o:speed -out:build/ed-screen.so
odin test scheduling/screen
roster_python() { uv run --no-project -p 3.13 --with ortools==9.15.6755 python "$@"; }
roster_python -m unittest discover -s benchmarks/roster

bench=benchmarks/roster/trade_bench.py
report=benchmarks/roster/trade_report.py
roster_python "$bench" build/screen-a 9301 9302 9303 --batch \
  --arms loki loki-bound matched matched-bound native native-bound
roster_python "$bench" build/screen-b 9303 9302 9301 --batch \
  --arms native-bound native matched-bound matched loki-bound loki
roster_python "$report" build/screen-{a,b} > build/screen.csv
roster_python "$report" --audit build/screen-{a,b} > build/screen-audit.csv
roster_python "$report" --audit --frozen 100 build/screen-{a,b} > build/screen-frozen.csv
```

For each released shift, keep the incumbent or transfer it to one eligible, available team member with enough rest from fixed work. Write each transfer's original preference gain as `g` and its indicator as `x`. Changes in hours, shifts, nights and weekends must fit the slack to **both** endpoints of each physician's fair bands. Weekly slack and pairs of conflicting assignments give more inequalities. Each row of `Ax <= b` measures changes from a checked incumbent. Giving up work frees capacity.

For any nonnegative integer row prices `y` and scale `S = 65536`, every legal reassignment satisfies

```text
S * gain <= b'y + (S*g - A'y)'x
         <= b'y + sum over shifts of max(0, best residual transfer gain)
```

The last step allows at most one transfer per shift. Divide by S and round down since points are integral. The helper uses at most 100 floating-point pivots to suggest prices, then recomputes the inequality from the original integer rows using 128-bit arithmetic. Missing rows, early termination or poor prices can leave a looser bound. **Only a certified zero skips the repair.** The solver sees the full unchanged repair model otherwise.

Replay regenerates screened releases and checks their bounds. It independently checks all returned assignments, including rejected and late proposals. `screened` counts on-time skips separately from solver calls (`trials`) and local proofs (`optimal`). `screen_ms` includes every check, even a late one. `wins_per_s` divides on-time improving repairs by the full budget. `elapsed_ms` includes shared construction and adapter teardown. Validation and saving logs are offline.

- `--audit` replays unscreened targeted arms and times five bounds on the same on-time releases. These use eligibility and leave, then fixed rest, then workload prices, then weekly and pair compatibility, then a binary transfer split. `caught / no_gain` measures recall among solver-proven zero gains. `tight / proofs` measures exact bounds among proven optima. Any bound below a returned gain fails verification.
- `--audit --frozen N` holds the starting roster fixed and solves all N releases per seed with all three backends, including would-be skips. Compare `avoided_ms` (observed model and solve time on skipped releases) with `screen_ms` (all checks). `confirmed` counts would-be skips independently proved optimal by that backend. Overlapping frozen gains cannot be added to a single roster.

### Faster targeted selection

Three opt-in selectors use the same zero-gain certificate, original workload constraints and fixed repair cap. Each backend accepts all three suffixes.

| Suffix | Ranking and sampling |
|---|---|
| `-bound` | Original targeted selection with screening. |
| `-ranked` | Cache preference scores for eligible, available physicians. Take a four-way maximum and subtract the current owner's score. Keep both original permutations and the stable sort. |
| `-partial` | Use the same cached scores. Group jobs by gain from zero to three. Shuffle only the group that straddles the cutoff, then sample just the compensating jobs from the remainder. |

The two new selectors require four physicians with at most eight released jobs each. The cache stores −1 for ineligible or unavailable choices. The incumbent is eligible, so the maximum always includes its score. Ownership, rest and workload slack can change after a move and stay out of the cache.

The original prefix consists of the best half of the requested jobs with ties broken uniformly. Ordering within a fully selected or fully excluded group cannot affect prefix membership. Partial sampling preserves the distribution over sets for a given team and roster, but consumes different random draws. Its subsequent teams and incumbents can diverge. Ranking scores never authorize skipping a solve.

After building the screening helper, run from the repository root with the `roster_python` function above and a fresh output directory.

```sh
roster_python benchmarks/roster/trade_bench.py build/selection 9301 9302 9303 \
  --seconds 9 --batch --arms loki-bound matched-partial native-ranked \
  loki-partial matched-ranked native-bound loki-ranked matched-bound native-partial
roster_python benchmarks/roster/trade_report.py build/selection > build/selection.csv
```

All arms pay for their own indexing and selection under the deadline. `index_ms` measures the extra score table. `select_ms` totals selection time including any late check. The six-second columns count only events returned by that checkpoint or an earlier deadline. Compare those gains with the final `gain`. For every `-ranked` trial, replay also runs the original selector against the same evolving incumbent, checks each team and release, and compares the final random-generator states. This equivalence applies to selection on identical inputs. Solver timeouts can still change subsequent trials.

### Indexed screening and binary transfer bounds

Rebuild `ed-screen.so` after changing the private benchmark helper. Both new arms use the same teams, partial sampler, four physicians, up to eight jobs each and 12 ms cap as `-partial`. All three solvers support both suffixes.

- `-fast` packs immutable times, workload contributions and eligible scores once per trial. Each check sends the current team, released IDs, all work owned by those physicians and their workload slack. The helper counts all weekly starts and excludes rest conflicts with fixed work only. Replay regenerates each bound with the original Python projection.
- `-split` also tries to tighten a positive calendar bound. The price search suggests a transfer with a fractional value near one half. Its value need not be accurate. For original gain G and binary transfer x, compute integer certificates U− for G − 96x and U+ for G + 96x on the same relaxation. If x is zero, G ≤ U−. If x is one, G ≤ U+ − 96. Thus `min(original, max(U−, U+ − 96))` is valid even when one case is impossible. The maximum original gain is 3 × 32, so a modified objective can earn at most 192. Only a certified zero skips a solve. Bonuses never enter repair models or scores.

Use `--sample-seed` to vary release selection independently of solver seed 1. Older runs default to sample seed 1. Compare `loki` with `loki-bound` for screening alone, `loki-partial` with `loki-fast` for projection cost, and `loki-fast` with `loki-split` for the extra certificate. Timeout differences can change later incumbents even with identical random draws.

After the build and shell setup above, use fresh directories for both passes.

```sh
roster_python "$bench" build/ns2-a 126401 126402 126403 --batch --sample-seed 1 \
  --arms loki matched-bound native-split loki-fast matched native-bound \
  loki-split matched-split native loki-bound loki-partial
roster_python "$bench" build/ns2-b 126403 126402 126401 --batch --sample-seed 17 \
  --arms loki-partial loki-bound native matched-split loki-split native-bound \
  matched loki-fast native-split matched-bound loki
roster_python "$report" build/ns2-{a,b} > build/ns2-live.csv
roster_python "$report" --audit build/ns2-{a,b} > build/ns2-audit.csv
roster_python "$report" --audit --split --frozen 100 build/ns2-{a,b} > build/ns2-frozen.csv
```

The evolving audit evaluates the split bound as a fifth level using the reference projection. Frozen audits with `--split` time the indexed implementation and check it against that reference outside the timer. They retain the original targeted sampler so all solvers face identical releases. Subtract both `index_ms` and `screen_ms` from `avoided_ms` to estimate net savings for that sample.

### Recovering a locally optimal assignment

The opt-in `loki-recover`, `matched-recover` and `native-recover` arms use the same partial sampler, split certificate and 12 ms solver fallback as `-split`. Rebuild the private helper after updating. Use the build commands and `roster_python` function above.

Each pricing dictionary proposes transfers with value greater than one half. Other jobs keep their current owner. Try the original dictionary, then the two split dictionaries if available. These are suggestions. A rounded assignment can violate constraints even when the LP solution is integral because the relaxation can omit rows.

For a positive bound, recompute the proposed change in original preference points without split bonuses. Accept only if it equals the certified upper bound and all constraints pass. Each released shift retains one owner by replacement. Starting from a checked roster, only physicians giving up or receiving shifts can change feasibility. The timed check rebuilds their complete schedules from the roster, including fixed work, calls the original ED checker and checks both ends of all workload bands. Every other physician retains a checked schedule. A match proves optimality for that release. On failure, solve the unchanged repair model. Zero bounds retain the ordinary screen.

```sh
bench=benchmarks/roster/trade_bench.py
report=benchmarks/roster/trade_report.py
roster_python "$bench" build/rec-a 137501 137502 137503 --batch --sample-seed 1 \
  --arms loki-split matched-recover native-split loki-recover matched-split native-recover
roster_python "$bench" build/rec-b 137503 137502 137501 --batch --sample-seed 17 \
  --arms native-recover matched-split loki-recover native-split matched-recover loki-split
roster_python "$report" build/rec-{a,b} > build/rec-live.csv
roster_python "$report" --audit --split --recover --frozen 100 build/rec-{a,b} > build/rec-frozen.csv
```

Live `screen_ms` includes candidate extraction and checking. `recovered` counts on-time positive certificates separately from zero skips (`screened`) and backend calls (`trials`). `wins` and `gain` include recoveries. Replay checks full rosters, including late results, regenerates the certificate with the reference projection and checks the recovered assignment and source.

The frozen recovery audit uses the partial sampler on a fixed starting roster. It alternates timing order for both screens and solves every release with every backend. `screen_ms` times split alone and `recovery_ms` times the full recovery path. Estimate incremental savings with `saved_ms - (recovery_ms - screen_ms)`. Both paths share indexing and zero skips. `proved_recovered` counts recovered optima also proved by the backend. `same_assignment` counts exact matches in changed ownership. Equal scores can lead to different subsequent releases.

### Breaking ties between recovered optima

The opt-in `-churn` and `-spread` arms start with the same `-recover` proposal. They can change only a positive, certified recovery. Zero skips and backend fallbacks follow the existing policy. Neither rule uses extra random draws or a secondary solver objective.

Consider the original recovery and every single exchange of two released shifts touching at least one reassigned shift. Keep only swaps with the same total preference points. Check eligibility, rest against all remaining work, weekly starts and both edges of every fair workload band. Check the winner again against the original roster rules and the unchanged gain certificate. These rules optimize over that small set of alternatives. They do not prove a global minimum number of moves.

- `-churn` minimizes the number of shifts changing owner relative to the incumbent immediately before this repair.
- `-spread` minimizes the number of physician-weeks at the weekly start limit, then minimizes changes. A week below the limit may still have no useful assignment available.

Keep the original recovery on an exact tie. Otherwise, among equally ranked improvements take the first in recovered shift order then released shift ID order. Every trial pays for its own tie-breaking. Replay regenerates the original recovery and the selected exchange before checking the recorded deltas. The complete roster is independently checked on every changed proposal.

After the build and shell setup above, use fresh output directories.

```sh
bench=benchmarks/roster/trade_bench.py
report=benchmarks/roster/trade_report.py
roster_python "$bench" build/tie-a 148601 148602 148603 --batch --sample-seed 1 \
  --arms loki-recover matched-churn native-spread loki-churn matched-spread \
  native-recover loki-spread matched-recover native-churn
roster_python "$bench" build/tie-b 148603 148602 148601 --batch --sample-seed 17 \
  --arms native-churn matched-recover loki-spread native-recover matched-spread \
  loki-churn native-spread matched-churn loki-recover
roster_python "$report" build/tie-{a,b} > build/tie-live.csv
```

`tie_ms` includes all tie-breaking time, even for late proposals. `retied` counts changed decisions on time. `churn_delta` and `full_delta` sum the local differences against the original recovery at each decision on that same trajectory. Negative values mean fewer changed shifts or fewer weeks at capacity. `reassignments` counts every accepted ownership change, including repeated changes to a shift. `final_changes` compares the final roster with the fair start and `full_weeks` counts physician-weeks at capacity in the final roster.

### Targeting scarce preference improvements

Three opt-in arms change which shifts and physicians enter the ordinary `-recover` release. They use the same indexed screening certificate, checked recovery, four physicians and fixed 12 ms solver fallback. No assignment is forced. A rank or an empty set of alternatives cannot justify skipping a solve.

Sample 12 shifts. For each, count other physicians who would score strictly higher on that shift, are eligible and available, have room that week and have enough rest from their current assignments. Counts are cached only while the roster stays unchanged. This is a heuristic for choosing the team. A transfer might still need compensating work to preserve fair workloads. A blocked physician might become available after other shifts move.

| Suffix | Choice among sampled shifts with at least one alternative |
|---|---|
| `-open` | Lowest incumbent score. |
| `-scarce` | Fewest alternatives, then lowest incumbent score. |
| `-return` | Same choice as `-scarce`, plus a compensating shift when available. |

Break remaining ties by sample order. Choose a recipient uniformly from the alternatives, then sample two other physicians. Use the partial sampler and ensure the target is released, replacing the last pick for its owner if necessary. If no sampled shift qualifies, use ordinary partial selection. The return variant also releases a shift owned by the recipient with identical hours, night and weekend contributions that the original owner could take in exchange. Maximize the return shift's preference change, then take the lowest ID. It displaces at most one pick, without changing the random draws. The solver can use either, both or neither side of this exchange.

After building the helper and defining `roster_python` above, run from the repository root with fresh directories.

```sh
bench=benchmarks/roster/trade_bench.py
report=benchmarks/roster/trade_report.py
roster_python "$bench" build/sc-a 159701 159702 159703 --batch --sample-seed 1 \
  --arms loki-recover matched-scarce native-return loki-open loki-scarce \
  matched-return native-recover loki-return matched-recover native-scarce
roster_python "$bench" build/sc-b 159703 159702 159701 --batch --sample-seed 17 \
  --arms native-scarce matched-recover loki-return native-recover matched-return \
  loki-scarce loki-open native-return matched-scarce loki-recover
roster_python "$report" build/sc-{a,b} > build/sc-live.csv
```

Replay independently recounts the on-time targets without the selector cache. `targets` counts nominated shifts and `few_options` counts those with one to three alternatives. `transfers` counts accepted transfers to the nominated physician. `returns` counts nominated compensating shifts and `exchanges` counts accepted moves using both nominated transfers. `upgrades` counts individual shifts gaining points in accepted repairs. `scarce_upgrades` restricts that count to shifts with one to three alternatives immediately before the repair. To compare the **same shifts** across trajectories, use `scarce_gain`, the net preference change including losses on the `initial_scarce` shifts with one to three alternatives at the common fair start. These metrics are for screened arms.

### Workload prices and global preference certificates

Use `loki-priced`, `matched-priced` or `native-priced` for an experimental selector with a global upper bound. These arms share the recovery screen, original objective, workload bands, repair models and fixed 12 ms limit. Each uses OR-Tools GLOP once during timed setup to suggest workload prices. The chosen backend still handles the repair solves. Only the roster benchmark imports GLOP.

Group shifts by site, start band, duration, night and weekend indicators. The relaxation assigns fractional counts from each group to physicians allowed at that site. It covers the group and preserves workload bands, dropping date-specific restrictions. Scale and round the workload row multipliers to integers. The proof works for **any** integer multipliers, even if the relaxation fails to optimize and we use zeros.

Let `S` be the positive integer scale, `y[p]` the four signed prices for physician `p`, `a[i]` the workload contributions of shift `i`, and `v[i,p]` the original preference points. Compute the following in integer arithmetic.

```text
adjusted[i,p] = S * v[i,p] - dot(y[p], a[i])
best[i] = max over eligible, available p of adjusted[i,p]
work[p,k] = max(y[p,k] * lo[p,k], y[p,k] * hi[p,k])
upper = floor((sum(best) + sum(work)) / S)
```

Every assignment adds its adjusted score plus its workload charge to the scaled objective. Each adjusted score is at most the shift maximum. Each physician's total charge is at most the sum of the four endpoint maxima. The ED hours and band endpoints are multiples of three, so a zero workload penalty enforces every band. This proves the bound for the entire fair roster. Equality with a checked roster proves global preference optimality and allows an early finish. Integer prices are stored with the first event. Replay checks the bound from the original shifts without solving the relaxation again.

A positive difference between a shift's best and current adjusted score contributes to the gap. Sample one such shift uniformly and pick a better adjusted recipient who can currently fit it. Add two other physicians. If the sampled shift has no such recipient, use the `-return` policy. One quarter of the time when possible, target a physician with room to move towards a more expensive workload endpoint and select three others. Always take this route if only workload slack remains. For each team member rank jobs by the best adjusted gain to another eligible team member, shuffle ties, and leave one random pick. Include the nominated shift if necessary. All transfers remain optional. A rank or a failed nomination never certifies a skip.

Run with fresh output directories after building the adapter and screen as above.

```sh
bench=benchmarks/roster/trade_bench.py
report=benchmarks/roster/trade_report.py
roster_python "$bench" build/price-a 181801 181802 181803 --seconds 15 --batch \
  --arms loki-priced loki-recover matched-priced native-priced loki-return
roster_python "$bench" build/price-b 181803 181802 181801 --seconds 15 --batch \
  --sample-seed 17 --arms loki-return native-priced matched-priced loki-recover loki-priced
roster_python "$report" build/price-{a,b} > build/price-live.csv
roster_python "$report" --audit --split --recover --priced --frozen 100 \
  build/price-{a,b} > build/price-frozen.csv
```

`global_upper` and `global_gap` are reported for priced runs. A nonzero gap gives an upper limit on remaining improvement. `index_ms` includes the price fit and selector initialization. Frozen runs sample from the same unchanged fair start and solve every release on all three backends, even for certified skips and recoveries. Gains there can overlap. Use live runs for final preference quality.

### Diagnosing fixed-budget ED proofs

`loki-priced-guided` is an opt-in variant of `loki-priced`. It changes only the Loki fallback after a positive screen without a checked recovery. The adapter uses level two linearization, loads the full root relaxation and uses its values to guide Boolean phases. It prioritizes hints from the screen's rounded root assignment, keeping the current physician on unmarked shifts. Even an infeasible suggestion may guide branching. The roster before repair still determines the gain, and a suggestion cannot justify a skip, a proof or an accepted assignment. The solver cap remains 12 ms. Keep `loki-priced` as the live reference. Faster local proofs can change the incumbent and which opportunities appear later, so compare live scores separately.

The optional `loki-priced-projected` arm uses the same guidance and eliminates assignments before serializing the local model. A shift with one remaining eligible physician is forced. For a shift with two choices, retain the hinted Boolean `x` and substitute `1 - x` for its alternative. Apply the substitutions to both endpoints of every row and to the objective. Restore the constant to the reported score and bound and reconstruct the original assignment IDs before checking the roster. If the reduced objective is constant, solve the original model. This changes the encoding only. The full roster constraints and gain calculation are identical.

Run the diagnostic after building both the adapter and the screen above. Each input directory needs the stored fair starts. Use fresh output directories for live trials.

```sh
bench=benchmarks/roster/trade_bench.py
diag=benchmarks/roster/repair_diagnostics.py
roster_python "$bench" build/proof-a 207101 207102 207103 --batch \
  --arms loki-priced loki-priced-guided matched-priced native-priced
roster_python "$bench" build/proof-b 207103 207102 207101 --batch --sample-seed 17 \
  --arms native-priced matched-priced loki-priced-guided loki-priced
roster_python "$diag" --frozen 100 --sweep build/proof-{a,b} > build/proof.csv
roster_python "$diag" --fallback --frozen 50 build/proof-{a,b} > build/fallback.csv
```

To include the smaller model in a frozen comparison, add `--projected` to the diagnostic command. This adds a fifth arm, `projected`. For live timing include `loki-priced-projected` in the benchmark arm list. Projection time counts toward elapsed time.

By default the diagnostic draws a fixed number of priced releases from each unchanged fair start. It solves every release, including certified zero and recovered cases. `--fallback` instead follows saved `loki-priced` events and takes up to that many on-time backend calls from each evolving trajectory. For each call all strategies get the same roster, team, release, objective and constraints. No diagnostic result changes the trajectory. Adapter order rotates, each solve starts fresh and all returned assignments undergo full validation. Elapsed milliseconds cover repair model construction through decoding, excluding shared selection, screening and independent verification.

`reason` distinguishes solver proofs (`proved`), an optimal retained score without solver proof (`proof_only`), a suboptimal positive improvement (`partial`), no improvement despite one existing (`missed`) and insufficient evidence (`unresolved`). The starting assignment remains available on timeout. A known optimum requires a checked witness reaching a valid upper bound. When necessary, a separate matched CP-SAT run of up to one second seeks a reference. Exclude `reference` rows and other budgets from the 12 ms comparison.

`--sweep` revisits the baseline Loki misses at 2, 5, 12, 25, 50 and 100 ms, reusing the baseline result at its existing limit. Separate deterministic trials use 0.005, 0.017 and 0.05 units of Loki work with the wall limit disabled. These conditional trials describe the difficult subset. They do not estimate unconditional success rates. Solver telemetry includes first reported solution, conflicts, decisions, LP and root time and deterministic work. LP times in nanoseconds are included in solve time. Gains on overlapping frozen releases cannot be added to a roster.

### Experimental LP tree and duration bounds

The optional tree uses a separate benchmark binary. Build both adapters and the ED screen from the repository root. Use fresh directories, the Python environment above and one solver worker.

```sh
source scripts/env.sh
export ZIG_GLOBAL_CACHE_DIR="$PWD/build/zig-cache"
scripts/roster-bench.sh tiny build/tree-tiny
odin build benchmarks/roster/screen -build-mode:dll -o:speed -out:build/ed-screen.so
odin build benchmarks/roster -define:LOKI_EXPERIMENTAL_PB=true -o:speed -out:build/roster-tree
bench=benchmarks/roster/trade_bench.py
diag=benchmarks/roster/repair_diagnostics.py
roster_python "$bench" build/tree-a 233901 233902 233903 --batch \
  --arms loki-priced loki-priced-counts matched-priced native-priced
roster_python "$bench" build/tree-b 233903 233902 233901 --batch --sample-seed 17 \
  --arms native-priced matched-priced loki-priced-counts loki-priced
roster_python "$diag" --tree --projected build/tree-{a,b} > build/tree-fixed.csv
roster_python "$diag" --tree --projected --fallback --frozen 50 build/tree-{a,b} > build/tree-stream.csv
roster_python benchmarks/roster/trade_report.py build/tree-{a,b} > build/tree-live.csv
roster_python -m unittest discover -s benchmarks/roster
```

The selector, scoring, screen, fair start and 12 ms solver cap are unchanged. The frozen comparison includes the original matched and native CP-SAT controls. The additional arms are as follows.

| Live | Diagnostic | Model and search |
|---|---|---|
| `loki-priced-tree` | `tree` | Exact projection, checked incumbent hints, LP tree |
| `loki-priced-counts` | `tree-counts` | Same plus duration bounds |
| `matched-priced-counts` | `matched-counts` | Linear CP-SAT with duration bounds |
| `native-priced-counts` | `native-counts` | Native CP-SAT with duration bounds |

The experimental build uses Loki's bounded dual simplex for small single-objective Boolean OPBs. It reuses the basis between nodes of one repair. Each integer row is divided by its coefficient gcd, rounding its upper bound down. The slack of the resulting inequality is also integral. A fractional slack can split all assignments into two exhaustive sets by rounding down and rounding up. Otherwise branch on a Boolean. Only integer checks of scaled dual multipliers, original formula evaluation and exhaustive branching establish a proof. Each accepted witness must satisfy the parsed model. The projected solution is reconstructed and checked on the original roster. A timeout keeps the best witness and a conservative bound. The experimental tree uses wall time only. Its LP work counter excludes the integer checks. The original tree falls back to ordinary search above 128 variables or 256 rows.

For the duration bounds, let a physician take `a` short, `b` regular and `c` long released shifts. The total is `n = a + b + c` and the hours are `9*n + 3*(c - a)`. Enumerate triples respecting the residual workload bands, hard hours, hard shift limit and number of available assignments in each length. Join the four physicians in pairs and keep triples participating in a partition of all released duration totals. For each nonempty subset of lengths, bound that physician's assignments by the minimum and maximum count across the surviving triples. Every feasible roster supplies a partition, so these redundant rows preserve all feasible assignments. Calendar, night, weekend and eligibility constraints remain in the model. The bounds are omitted for other durations or team sizes. Time for computing them counts toward both live time and diagnostic elapsed time.

### Experimental Boolean strategy selection

The same experimental adapter accepts `binary-auto` for single-objective Boolean OPBs. The existing ED arms keep their original strategies. For a three-variable weighted cover, run the following from the repository root after building `build/roster-tree` above.

```sh
cat > build/cover.opb <<'EOF'
* #variable= 3 #constraint= 2
min: 3 x1 4 x2 2 x3 ;
1 x1 1 x2 >= 1 ;
1 x2 1 x3 >= 1 ;
EOF
build/roster-tree build/cover.opb 12 1 hints 3 default portfolio - 0 binary-auto - -
```

The expected optimum is 4 with only `x2` selected. Replace `binary-auto` with `binary-tree` or `default` for the original tree or ordinary solver. The limit is 12 ms, the seed is 1 and the argument after `hints` is the variable count. The final dash omits the hint file.

The core selector can solve independent weighted sums by exact dynamic programming. On the LP path it can group pairwise conflicts into at-most-one rows. When each variable has a direction that can only help feasibility, it uses Boolean branching. It tries a greedy start if the initial assignment fails, scores fractional variables by fractionality times row count and tries rounding toward feasibility. All candidates must pass the original formula check. Mixed-polarity clauses alone use watched clauses with the LP disabled. Other mixed models use the integer slack tree.

Both experimental tree paths selected by `binary-auto` can fix Boolean values using the integer certificate for strict improvement. If the minimum over the current box is `b <= 0` and the coefficient of a free Boolean is `a`, choosing its more expensive value raises the minimum to `b + abs(a)`. Only a strictly positive result rules out that value. The fixing lasts for the current subtree.

### Assignment stability and in-process tree solves

These three opt-in arms use the same priced sampler, screening certificates, workload constraints, exact duration rows and projected Boolean tree as `loki-priced-counts`. The packed adapter sends signed integer interval rows directly to a private Odin library. It constructs a fresh model for every solve. Use the standard and experimental executables and screen above for comparison. Build the library separately.

```sh
source scripts/env.sh
export ZIG_GLOBAL_CACHE_DIR="$PWD/build/zig-cache"
odin build benchmarks/roster/packed -build-mode:dll -o:speed \
  -define:LOKI_EXPERIMENTAL_PB=true -out:build/roster-packed.so
bench=benchmarks/roster/trade_bench.py
diag=benchmarks/roster/repair_diagnostics.py
roster_python "$bench" build/ch-a 247101 247102 247103 --batch \
  --arms loki-priced-counts loki-priced-packed loki-priced-stable \
  loki-priced-polish matched-priced native-priced
roster_python "$bench" build/ch-b 247103 247102 247101 --batch --sample-seed 17 \
  --arms native-priced matched-priced loki-priced-polish \
  loki-priced-stable loki-priced-packed loki-priced-counts
roster_python "$diag" --stability build/ch-{a,b} > build/ch-fixed.csv
roster_python "$diag" --stability --fallback --frozen 50 build/ch-{a,b} > build/ch-moving.csv
roster_python benchmarks/roster/trade_report.py build/ch-{a,b} > build/ch-live.csv
roster_python -m unittest discover -s benchmarks/roster
```

- `loki-priced-packed` measures the adapter change alone. It keeps the 12 ms preference solver limit. The live clock includes all preparation, solving and integration.
- `loki-priced-stable` minimizes edits in each improving fallback repair. Once the primary optimum is proved, pin that score, maximize the number of incumbent owners and use the time left in the same 12 ms budget. Keep the first solution if time expires or the second solve fails to prove a strict reduction in edits. Certified recoveries are unchanged.
- `loki-priced-polish` targets differences from the common fair starting roster. Reserve up to the final 300 ms of the live budget, capped at half the remaining time after setup. If the global preference bound is reached early, allow up to 300 ms immediately within the same deadline. Select an already changed shift and its two owners, then favor teammates linked by other changes. Release only changed shifts, at most the original count per physician. Pin the current local preference score and maximize restored owners with the same per-call cap. Accept only proven improvements in restored owners. The set of changed shifts strictly shrinks on acceptance. This phase can reduce the time available to find preference improvements.

`final_changes` counts differences between delivered and starting rosters. `reassignments` counts edits across accepted proposals, including repeated edits. `restored` counts shifts returned in the final pass. `polish_ms` includes that whole phase's calls and `tie_ms` includes secondary solver time for these arms. Timing fields overlap. `tie_optimal` and `tie_timeouts` count on-time secondary outcomes separately from preference proofs and productive preference repairs. Late proposals are checked and excluded.

The `--stability` diagnostic compares the original Loki and CP-SAT controls with tree-counts, packed-counts and stable. Its fallback stream follows the recorded `loki-priced-counts` trajectory. For each proved secondary optimum it also runs an offline one-second matched CP-SAT check on the unprojected model with only the original constraints and a preference equality. Final restoration is a trajectory policy evaluated live.

### Faster priced selection and screening

The opt-in arms `loki-priced-quick`, `matched-priced-quick` and `native-priced-quick` share the same faster sampler and screen. Loki uses the packed tree with duration rows. The two CP-SAT variants retain their respective matched and native models. Use `loki-priced-packed` to isolate the selection and screening change, and `loki` for the fixed-budget unscreened control.

Build the standard executable, packed library and screen as above. Rebuild the screen after updating the checkout. Use the `roster_python` function above and fresh output directories.

```sh
odin build benchmarks/roster/screen -build-mode:dll -o:speed -out:build/ed-screen.so
bench=benchmarks/roster/trade_bench.py
roster_python "$bench" build/quick-a 263501 263504 --batch --arms \
  loki loki-priced-packed loki-priced-quick matched-priced-quick native-priced-quick
roster_python "$bench" build/quick-b 263504 263501 --batch --sample-seed 17 --arms \
  native-priced-quick matched-priced-quick loki-priced-quick loki-priced-packed loki
roster_python benchmarks/roster/trade_report.py build/quick-{a,b} > build/quick.csv
```

On little-endian CPython 3.13 the sampler buffers the same 32-bit generator words used by ordinary Python sampling. The native helper reproduces the shuffle, stable gain sort, random tail choice and mandatory target inclusion. It supports four physicians, at most 40 owned shifts per physician and a release count of 1 to 8. The original selector handles the scarcity fallback.

The screen refreshes each physician's sorted calendar and workload margins after any change to their work set. A chronological scan counts all incumbent work in each week and excludes released intervals from fixed rest checks. Weekly and rest rows only inspect the move columns for their jobs. They enter the same integer certificate in the same order. Offline replay still uses the original Python sampler and reconstructs the screen from the schedule. All setup and buffer refills count toward live time.

### Checking a tighter global preference bound

Run `roster_python benchmarks/roster/trade_report.py --duration-bound build/quick-{a,b}` to add `duration_upper` and `duration_gap` to replay. These fields are empty for unpriced runs. The additional certificate runs offline and cannot skip live repairs or shorten the benchmark.

For each shift use its integer price from the original global certificate, the best scaled preference minus workload charge over eligible physicians. Because every shift is covered once, total scaled points equal the sum of shift prices plus the sum of individual net points (scaled preference minus shift price). Bound each physician's net points independently. Group eligible shifts into six-hour, nine-hour day, nine-hour night and twelve-hour classes. Enumerate integer class counts satisfying hours, shift and night bands and the hard shift cap. Within each class take the largest eligible net values up to the exact count, including negative values. Every actual physician schedule is covered by this relaxation. Independent maxima may reuse the same shift and omit rest, weekly and weekend restrictions. These relaxations apply only to the upper bound. The roster itself must pass all checks.

Take the lower of both bounds and round down to whole points. A zero gap proves maximum preference conditional on optimal workload fairness. A positive gap may include relaxation error. Offline proofs are separate from proofs reached inside the clock.

### Preference exchanges

`champ-ed-exchange` pairs Loki priority and native CP-SAT at five seconds each with presolve and LP disabled. Seeds 9201–9203 each have identical ordinary-order models with three suggestion sets. The first suggests 24 weeks, the second all 26 weeks, and the third the complete roster after three passes over pairs of shifts within each week. A swap must improve total preference points, preserve weekly shift counts and satisfy every hard limit. The suggestions remain reversible. Separate Loki trials compare checked first and final solutions at 0.4 work units.

`champ-ed-exchange-standard` compares the exchanged starts with standard Loki priority and matched and native CP-SAT. Both suites compute suggestions offline. Compare `start_score` against `greedy_score` for construction gains and against the returned score for subsequent search gains. Solver times exclude constructing the suggestions.

`champ-ed-balanced` repeats the direct comparison on seeds 9301–9303 with exchanges restricted to shifts of equal duration, overnight status and weekend status. This preserves each physician’s original hours, nights, weekends and weekly counts in the suggestions. Subsequent optimization can change those totals within the original limits. In the exchange and balanced reports, `load_changes` counts physicians whose returned total shifts, hours, nights or weekends differ from the greedy roster.

## What runs

- Tiny enumerates five two-person cases, tests seven corruptions and an alternate optimum, then checks both adapters. Full cover requires A on day and B on night. Losing B makes full cover impossible and leaves one slot achievable with vacancies.
- Baseline adds slack, tight, scarce-night and one-absence repair cases. Each slot needs one worker. A twelve-hour rest follows a twelve-hour shift. The single objective maximizes occupied slots. Repair measures changes from a feasible pre-absence roster. It gives neither solver hints or a churn penalty.
- Generator v2 uses data seeds 17 and 83 for tuning and holdout. Their OPB hashes must be disjoint. The first pilot reused a repair input and is excluded. One worker per solver, serial alternating order, default search, seed 1 at 1, 10 and 60 seconds, seed 2 at one second and a fixed-seed tuning repeat. Loki consumes its search seed only during LNS. Zero tries means no seed experiment there.
- Optional local Continuum files add one second each for two target-480 feasibility cases and two maximizations. Keep their OPBs and witnesses private. Only the encoded inequalities and objective can be checked for these files. The expected optima are 479 and 480. Missing files skip these pairs.
- Both adapters read identical linear OPB. The Odin adapter calls Loki. Python runs CP-SAT externally and validates each true-ID list against OPB. The synthetic checker separately reads original eligibility, availability, locks, staffing and times, sorts each person's work and recomputes coverage. The baseline uses a single priority. The coverage suite also records the active goal and proven prefix for ordered objectives.

## Reading the evidence

manifest.json freezes the plan, options, hashes, host and versions. Each trial ID links trials.jsonl, events.json, raw adapter output (.txt) and any witness (.json). Slot IDs encode day index, site and role. OPB variables index the assignment list starting at one. Negative costs represent positive coverage. Negate the final minimization bound to obtain the upper bound. Missing scores stay null. A feasible timeout retains its witness. A proof timestamp is the solver return time.

Build includes OPB parsing and model construction. Solve starts at the solver call. Export covers event and witness serialization through the last timing sample. Process latency includes interpreter startup, imports and teardown. Linux wait4 peak RSS includes runtime and launch overhead. Generation and independent validation are offline. Deterministic work units are solver-specific. Compare Loki work only within matching accounting.

Loki's first reported time comes from Search.first_incumbent_time. CP-SAT uses callback entry. Ordinary improvements expose costs only. Separate stop-at-first trials timestamp callback entry and subsequently validate the returned assignment. Only those runs have first_checked_ms. Never project the final bound back onto an earlier event. Replay recomputes verdicts, scores, event histories and search summaries from saved inputs and raw outputs. Process elapsed time and RSS are external observations.

Wins rank witness coverage then completion, with coverage alone for first runs. Summary times use every trial in the named group, including repeats. Unfinished trials count beyond the cap for nearest-rank p95. Read the individual rows for small samples. The comparison command excludes local cases and checks ordered input hashes, limits, modes and seeds.

## Original baseline

Linux x86-64 i5-1135G7, Odin dev-2026-12 709b1cf speed build, Loki e40bfae with benchmark working diff, Python 3.13.18, OR-Tools 9.15.6755. This summary covers 98 synthetic trials. Raw runs and the machine-specific reference stay in ignored directories. The comparison script excludes local Continuum trials from both inputs.

| Population | Pairs | Loki wins / ties / losses | Loki median / p95 ms | CP-SAT median / p95 ms |
|---|---:|---:|---:|---:|
| Tiny | 5 | 0 / 5 / 0 | 0.145 / 0.275 | 2.131 / 3.224 |
| Tune first | 4 | 0 / 3 / 1 | 1.209 / 1.770 | 5.231 / 8.959 |
| Holdout first | 4 | 1 / 2 / 1 | 0.820 / 1.471 | 5.293 / 12.222 |
| Tune 1 s | 12 | 0 / 12 / 0 | 0.949 / 4.708 | 7.348 / 12.193 |
| Holdout 1 s | 8 | 0 / 8 / 0 | 1.165 / 2.867 | 5.847 / 12.268 |
| Tune 10 s | 4 | 0 / 4 / 0 | 0.975 / 3.607 | 6.326 / 13.898 |
| Holdout 10 s | 4 | 0 / 4 / 0 | 1.259 / 3.531 | 6.181 / 9.190 |
| Tune 60 s | 4 | 0 / 4 / 0 | 0.833 / 3.998 | 6.507 / 8.077 |
| Holdout 60 s | 4 | 0 / 4 / 0 | 1.057 / 3.018 | 8.737 / 12.576 |

All synthetic runs finished their assigned task. Across the 36 non-tiny optimization pairs, median build / solve / export was 0.156 / 1.109 / 0.071 ms for Loki and 3.431 / 6.357 / 0.140 ms for CP-SAT. Median process times were 2.69 and 675.18 ms. Python startup dominates the latter. Median process peaks were 20,064 and 98,738 KiB. The tight tuning repeat took 3.93 and 4.71 ms for Loki, 8.91 and 10.96 ms for CP-SAT. Small differences warrant repetition.

**The first measured bottleneck is improving coverage on larger inputs.** In the separate one-second local probes, Loki built s0 in 4.13 ms, reported a first incumbent at 106 ms and ended at 429/480. On s1 those figures were 2.93 ms, 125 ms and 410/480. Both upper bounds remained 480. CP-SAT returned unknown on both. All four target trials were unknown. All eight local trials hit their limits. The results leave the expected optima unconfirmed. The small synthetic cases finish too quickly to predict month-scale performance.

No solver default changed. The next experiment should measure where search spends the remaining time, including cardinality propagation and explanation costs. Native formulations, tuned configurations, portfolios, longer local limits and a peer-review control remain unmeasured. No operational deadline or acceptable churn has been established.
