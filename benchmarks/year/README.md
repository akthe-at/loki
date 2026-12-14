# Yearly shift quotas

Run from the repository root on Linux. The year experiment uses Odin and
the Python standard library. The [roster controls](../roster/README.md)
also need OR-Tools. Use a fresh output directory per run.

```sh
scripts/year-bench.sh build/year-candidate
python3 benchmarks/year/report.py build/year-candidate
scripts/roster-bench.sh baseline build/roster-candidate
python3 benchmarks/roster/compare.py bench/roster/baseline.jsonl build/roster-candidate/trials.jsonl
```

The year workload measures the encoding choice directly. The roster
harness runs unchanged models as regression controls. Its OPB adapter
does not invoke the year example's minimum-only switch. Establish the
local reference on the old build before comparing changes.

## Experiment

Each doctor works 25–30 days, with no consecutive shifts. Every day
requires three doctors among 40 over 365 days. Seeds 1–10 determine
availability. The example uses 2026 without a seed. Allocate all
14,600 work bits first and keep the same rule order across these models.

With a positive minimum, the year example defaults to a hybrid model.
Try `odin run examples/year -o:speed -- --min 25`. Without a minimum,
the model still uses native sums for daily coverage and upper quotas.

- `--native` uses Boolean linear sums throughout.
- `--counter` uses sequential counters throughout.
- `--min-counter` explicitly selects the default. The report calls this
  arm `minimum`. Only the 40 lower quotas use counters.

The benchmark selects each arm explicitly. This policy is local to
the year example. Library callers still choose their encoding.

Each process solves one case. The script rotates arm order, fixes Luby
restarts and disables the LP. The 60 s limit starts inside search.
Model construction is separate. Solve time includes solver construction.
The example checks availability, leave, daily staffing, rest and quotas
outside those clocks. Process peaks are Linux VmHWM in KiB at build
and solve completion. These include the runtime.

The first pass uses a speed build. The second adds LOKI_PROFILE for
diagnostics. Each row records conflicts, decisions and counted search
work. Diagnostic rows also count dequeued trail entries and the lengths
of clauses used as reasons during first-UIP resolution, including heads
and any guards. These omit initial conflict clauses and minimization.
Timing linear explanations includes calls outside resolution too, so
do not add that time to analysis time. Speed rows leave diagnostic fields
at zero. The report rejects missing trials, non-Sat results and divergent
work, conflict or decision counts. Inspect trials.tsv for unfinished runs.

Keep the working directory under build/ so the manifest, raw trials,
binaries and report stay local.

## First comparison

Measured on an i5-1135G7, Linux x86-64, Odin 709b1cf, Loki eef1b1a plus
the quota experiment. All 30 speed runs and all 30 diagnostics solved.
Times are a single speed observation per case, in seconds.

| Seed | Native | Counter | Minimum only |
|---|---:|---:|---:|
| 1 | 3.3657 | 8.8820 | 0.7216 |
| 2 | 2.7151 | 1.9832 | 1.5894 |
| 3 | 2.3996 | 2.5818 | 2.6050 |
| 4 | 2.1335 | 8.5795 | 1.0160 |
| 5 | 3.4738 | 3.4138 | 0.9054 |
| 6 | 2.8762 | 2.9934 | 0.6138 |
| 7 | 0.4879 | 5.8301 | 1.5571 |
| 8 | 19.4148 | 3.3720 | 0.9608 |
| 9 | 2.6408 | 4.1064 | 0.6343 |
| 10 | 5.5004 | 1.8268 | 1.2526 |

Medians across seeds, except wins and pooled literals per 1UIP reason.

| Arm | Wins vs counter | Solve s | Build ms | Build peak KiB | Conflicts | Work | Propagated | Literals/reason |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| native | 6 | 2.7957 | 1.90 | 4408 | 122656.0 | 960512162.0 | 2790506.5 | 217.05 |
| counter | — | 3.3929 | 72.33 | 114296 | 4301.0 | 169872196.5 | 21715290.5 | 4.56 |
| minimum | 9 | 0.9884 | 31.55 | 48878 | 2577.5 | 64578519.5 | 5923527.0 | 6.74 |

Native reasons were long. Analysis used a median 55% of diagnostic solve
time, with linear explanation construction accounting for about 24% of
solve time. On the full counter the median propagation share was 69%.
The minimum-only variant kept reasons short and required about a quarter
as many dequeued assignments as the full counter. Changing the encoding
also changes search order and conflicts, so the time difference cannot
be attributed to a single operation.

We accepted the memory cost for this example because both median and worst
solve time improved over native. The hybrid used about 11 times the native
build peak and did not beat the full counter on every seed. Seed 3 also
illustrates why the clock matters. Its minimum-only solve was 23 ms
slower, while its construction was cheaper. The stated comparison uses
solve time. The original ten-for-ten target remains open.

Including build time, minimum-only won the original ten pairs. This was
fragile. In two additional seed 3 pairs with order reversed between runs,
the full counter solved in 2.603 and 2.537 s versus 2.612 and 2.645 s
for minimum-only. Including construction, minimum-only won one of these
two repeats. The original result above retains the losing seed.

The Lesson 20 control replay verified 106 trials. All 49 synthetic Loki
trials tied the frozen reference on coverage and completion. All 20
holdout trials also matched on work, conflict counts and changed shifts.
The 16 holdout optimization runs took a median 0.968 ms versus 1.192 ms
previously. These small timings on unchanged inputs give no evidence for
the quota switch. The knapsack example and four-product seed 83 matched
brute force. The year runs supply the direct evidence for the switch.
