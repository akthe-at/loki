"""Replay ED workload witnesses and emit one CSV row per solver trial."""

import csv
import json
import sys
from collections import Counter
from itertools import groupby
from pathlib import Path

import ed
import opb
import runner
import workload
from cases import digest
from checks import require
from workload_bench import achieved, check_witness


def ceiling(case: dict, limits: list) -> int:
    """Relax calendar constraints and bound site and time matches separately."""
    total = 0
    for k, weight in enumerate((1, 2)):
        demand = Counter((s, a % 24 // 8)[k] for a, _, s in case["slots"])
        capacity = Counter()
        for pref, cap in zip(case["preferred"], limits, strict=True):
            capacity[pref[k]] += cap
        total += weight * sum((demand & capacity).values())
    return total


def summarize(row: dict, stages: list, upper: int, score: dict | None) -> dict:
    """Keep missing incumbents distinct from a retained construction."""

    def at(ms: int) -> int | None:
        return max((-e["cost"] for e in row["events"] if e["ms"] <= ms), default=None)

    start = stages[-1]
    initial = stages[0]
    final = score or {}
    phase = next((s for s in stages if s["stage"] == "fair"), None)
    return {
        "seed": row["seed"],
        "mode": row["mode"],
        "arm": row["arm"],
        "greedy": initial["points"],
        "fair_start": phase["points"] if phase else None,
        "start": start["points"],
        "at_1s": at(1000),
        "at_3s": at(3000),
        "final": final.get("points"),
        "gain": final["points"] - start["points"] if score else None,
        "fair_cost": final.get("penalty"),
        **dict(zip(workload.DIMENSIONS, final.get("total", [None] * 4), strict=True)),
        "fair_proof": ("optimal" if phase["penalty"] == 0 else "incumbent")
        if phase
        else "off",
        "status": row["status"],
        "solver_ub": row["upper"],
        "relaxed_ub": upper,
        "greedy_ms": round(initial["ms"]),
        "fair_ms": round(phase["ms"]) if phase else None,
        "start_ms": round(start["ms"]),
        "setup_ms": round(row["setup_ms"]),
        "build_ms": round(row["build_ms"]),
        "first_ms": round(row["first_reported_ms"])
        if row["first_reported_ms"] is not None
        else None,
        "solve_ms": round(row["solve_ms"]),
        "end_ms": round(row["end_ms"]),
        "lns_tries": row["lns_tries"],
        "lns_gains": row["lns_gains"],
    }


def replay(root: Path, seed: int, mode: str, rows: list) -> list:
    """Recompute all workload scores from original slot intervals and true IDs."""
    case = ed.generate(seed)
    bands = workload.targets(case)
    name = f"{seed}-{mode}-full-ordinary"
    path = root / f"{name}.opb"
    problem = opb.read(path)
    assignments = list(ed._index(case, []))
    model_hash = digest(path)
    stages = json.loads((root / f"{name}.stages").read_text())
    require(stages[0]["roster"] == case["greedy"], "greedy mismatch")
    for stage in stages:
        score = workload.measure(case, stage["roster"], bands)
        require(
            all(stage[k] == score[k] for k in score if k in stage), "stage mismatch"
        )
        stage.update(score)
    limits = [case["capacity"]] * len(bands)
    hints = list(map(int, (root / f"{name}.hints").read_text().split()))
    opb.verify(problem, hints, -stages[-1]["points"])
    require(
        [assignments[x - 1] for x in hints] == list(enumerate(stages[-1]["roster"])),
        "changed suggestions",
    )
    allowed = achieved(case, stages, bands) if mode in ("fair", "repair") else None
    if allowed is not None:
        limits = [min(case["capacity"], b[1][1]) for b in allowed]
        for stage in stages[2:]:
            require(
                workload.measure(case, stage["roster"], allowed)["penalty"] == 0,
                "stage drift",
            )
    upper = ceiling(case, limits)
    results = []
    for row in rows:
        require(model_hash == row["sha256"], "model mismatch")
        raw = root / f"{seed}-{mode}-{row['arm']}.txt"
        stats, events, bits, cost, bound = runner.decode(raw.read_text())
        require(
            row["status"] == stats["status"] and row["events"] == events,
            "event mismatch",
        )
        score = None
        if bits is not None:
            opb.verify(problem, bits, cost)
            score = check_witness(case, assignments, bits, cost, bands, allowed)
            require(-cost <= upper and -bound == row["upper"], "bound mismatch")
            require(
                all(score[k] == v for k, v in row["final"].items()), "final mismatch"
            )
        results.append(summarize(row, stages, upper, score))
    return results


def main() -> None:
    """Read contiguous paired blocks from each directory in order."""
    writer = None
    for directory in sys.argv[1:]:
        root = Path(directory)
        rows = map(json.loads, (root / "results.jsonl").read_text().splitlines())
        for (seed, mode), group in groupby(rows, lambda x: (x["seed"], x["mode"])):
            results = replay(root, seed, mode, list(group))
            if writer is None:
                writer = csv.DictWriter(
                    sys.stdout, fieldnames=list(results[0]), lineterminator="\n"
                )
                writer.writeheader()
            writer.writerows(results)


if __name__ == "__main__":
    main()
