"""Replay saved repair deltas, or compare solvers on identical frozen subproblems."""

import argparse
import csv
import json
import sys
from collections import Counter
from pathlib import Path
from random import Random
from time import perf_counter as now

import ed
import trades
import workload
from checks import require
from trade_bench import SOLVERS, verify


def replay(root: Path, row: dict) -> dict:
    """Recheck the fixture, recorded stages, every proposal and all aggregate gains."""
    seed, arm = row["seed"], row["arm"]
    case = ed.generate(seed)
    data = json.loads((root / f"{seed}.json").read_text())
    stages = data.pop("stages")
    require(all(row[k] == v for k, v in data.items()), "metadata drift")
    bands = workload.targets(case)
    require(stages[0]["roster"] == case["greedy"], "greedy drift")
    for index, stage in enumerate(stages):
        score = workload.measure(case, stage["roster"], bands)
        require(index < 2 or not score["penalty"], "unproven fairness")
    start = stages[-1]["roster"]
    require(score["points"] == row["start"], "start mismatch")
    events = json.loads((root / f"{seed}-{arm}.json").read_text())
    result = verify(case, start, arm, events, row["seconds"])
    require(all(row[k] == v for k, v in result.items()), "result mismatch")
    stats = result["stats"]

    def gain(t: float) -> int | None:
        if t < row["setup"]:
            return None
        return sum(
            max(e["gain"], 0) for e in events if e["t"] <= min(t, row["seconds"])
        )

    return {
        "run": root.name,
        "seed": seed,
        "arm": arm,
        "deadline_s": row["seconds"],
        "first_ms": round(stages[0]["ms"]),
        "fair_ms": round(stages[2]["ms"]),
        "setup_ms": round(row["setup"] * 1000),
        "start": row["start"],
        "gain_3s": gain(3),
        "gain_4s": gain(4),
        "gain_5s": gain(5),
        "gain": gain(row["seconds"]),
        "final": row["final"],
        "fair_cost": 0,
        "trials": sum(
            stats.get(k, 0) for k in ("optimal", "feasible", "unknown", "pass")
        ),
        **{
            k: stats.get(k, 0)
            for k in ("optimal", "feasible", "unknown", "wins", "multi")
        },
        "last_return_ms": round(events[-1]["t"] * 1000) if events else None,
        "late_ms": round(result["overrun"] * 1000, 2),
    }


def frozen(root: Path, n: int) -> list:
    """Hold all incumbents fixed to isolate per-neighborhood outcomes and costs."""
    from ortools.sat.python import cp_model  # noqa: F401 - warm adapters

    rows = []
    for path in sorted(root.glob("[0-9]*.json")):
        if not path.stem.isdecimal():
            continue
        data = json.loads(path.read_text())
        case = ed.generate(data["seed"])
        bands = workload.targets(case)
        start = data["stages"][-1]["roster"]
        s = workload.Schedule(case, start, bands)
        rng = Random(1)  # noqa: S311 - same sample for every solver
        stats = {arm: Counter() for arm in SOLVERS}
        with trades.batch(root, data["ms"], direct=False) as worker:
            for j in range(n):
                team, released = trades.select(
                    s, rng, data["size"], data["count"], targeted=True
                )
                gains = []
                bounds = []
                for arm in SOLVERS[j % 3 :] + SOLVERS[: j % 3]:
                    begin = now()
                    changes, status, ub = trades.repair(
                        s, team, released, arm, root, data["ms"], worker
                    )
                    stats[arm]["ms"] += 1000 * (now() - begin)
                    stats[arm][status] += 1
                    if status == "unknown":
                        continue
                    roster = start.copy()
                    for i, p in changes:
                        roster[i] = p
                    check = workload.measure(case, roster, bands)
                    require(check["penalty"] == 0, "invalid repair")
                    gain = check["points"] - data["start"]
                    gains.append(gain)
                    bounds.append(ub)
                    stats[arm]["gain"] += max(0, gain)
                if gains:
                    require(max(gains) <= min(bounds), "contradictory local bound")
        for arm, v in stats.items():
            rows.append(
                {
                    "seed": data["seed"],
                    "arm": arm,
                    "mean_ms": round(v["ms"] / n, 3),
                    **{k: v[k] for k in ("optimal", "feasible", "unknown", "gain")},
                }
            )
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", type=Path, nargs="+")
    parser.add_argument("--frozen", type=int, default=0)
    args = parser.parse_args()
    output = []
    for directory in args.roots:
        if args.frozen:
            output.extend(frozen(directory, args.frozen))
        else:
            output.extend(
                replay(directory, json.loads(line))
                for line in (directory / "results.jsonl").read_text().splitlines()
            )
    writer = csv.DictWriter(sys.stdout, fieldnames=list(output[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(output)
