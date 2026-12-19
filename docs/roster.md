# Repairing an existing roster

The opt-in scheduling library works in process through [Python](../python/loki_roster.py), [Go](../go/roster/roster.go) and `loki_roster_repair` in [C](../include/loki.h). It needs a feasible assignment and explicit workload limits. To preserve an already proven fairness optimum, pass the corresponding per-worker bands intersected with all hard limits. Use the general model API for initial construction and for additional constraints outside this schema.

To build the Python shared library with Odin and Zig, run `LOKI_OPT=speed scripts/test_python.sh` and set `PYTHONPATH=python` from the repository root. This example swaps two shifts so that each worker gets their preferred assignment.

```python
from loki_roster import Limits, Shift, repair

one_shift = Limits((8, 1, 0, 0), (8, 1, 0, 0))
result = repair(
    [Shift(0, 8), Shift(24, 32)],
    [one_shift, one_shift],
    [[0, 3], [3, 0]],
    [0, 1],
    weekly=1,
    rest=8,
    rounds=10,
)
assert result.owners == (1, 0)
assert result.score == result.upper_bound == 6
```

The equivalent Go example uses the static archives included in the Go module.

```go
package main

import (
    "context"
    "fmt"
    "github.com/akthe-at/loki/go/roster"
)

func main() {
    one := roster.Limits{Lower: roster.Load{8, 1}, Upper: roster.Load{8, 1}}
    s := roster.Schedule{
        Shifts: []roster.Shift{{Start: 0, End: 8}, {Start: 24, End: 32}},
        Workers: []roster.Limits{one, one},
        Points: [][]int8{{0, 3}, {3, 0}},
        Weekly: 1, Rest: 8,
    }
    result, err := s.Repair(context.Background(), []int32{0, 1}, roster.Options{Rounds: 10})
    if err != nil {
        panic(err)
    }
    fmt.Println(result.Owners, result.Score) // [1 0] 6
}
```

- IDs start at zero. Supply shifts in start order using integer hours from a common origin. The two optional flags count night and weekend assignments. Each limit vector gives hours, shifts, nights and weekends in that order. Weekly caps count starts per consecutive 168-hour block. Rest is the minimum gap between assignments.
- Each shift needs one owner. Encode eligibility, leave and site restrictions in the preference matrix. Use `-1` for unavailable and `0..3` for eligible. To fix a shift permanently, make only its owner eligible.
- By default a round selects up to four workers and ranks transfers by adjusted preference, keeping a random shift for possible trades. Optional signed workload prices use 360360 units per point. Zero prices are valid. The native sampler has its own seeded random stream. It requires no external solver. For one specific neighborhood pass `team=[0, 1], released=[0, 1]` in Python or the corresponding `Team` and `Released` slices in Go. Supply two to four distinct workers and at most 32 strictly increasing shift IDs they own. All other assignments remain fixed for that round.
- The default is one round, up to eight shifts per worker and 12 ms per fallback solve. Use `rounds` and `time_limit` for longer searches. Python limits are seconds and Go uses `time.Duration`. The overall limit covers the native call's search and setup. A final check or operation can overrun. Cancellation uses a Python `Stop` or Go context. The input assignment is unchanged in both bindings.
- The screen uses an integer upper bound. A zero bound proves no preference gain. A verified candidate reaching the bound also avoids search. Other neighborhoods use the Boolean LP tree with ordinary search as a fallback. An optional `reference` assignment requests fewer changes on tied preference scores. This uses a joint integer objective and sends ties through the solver.
- `screened`, `recovered` and `solves` count the three paths. `proven` counts local preference proofs. `last_bound` bounds the last round's gain relative to that round's starting score. `upper_bound` is a global preference bound from eligible scores and workload prices. Equality with `score` certifies the total preference optimum under the supplied constraints.
