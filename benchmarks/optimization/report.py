"""Summaries by family and deadline. The unit for a paired comparison is one model."""

import csv
from collections import Counter, defaultdict
from itertools import combinations
from math import ceil
from pathlib import Path
from statistics import mean, median

from checks import PROOF


def _median(values: list) -> float | None:
    return median(values) if values else None


def _p95(values: list) -> float | None:
    return sorted(values)[ceil(0.95 * len(values)) - 1] if values else None


def _ms(values: list, key: str) -> list[float]:
    return [r[key] / 1e6 for r in values if r[key] is not None]


def _stats(runs: list) -> dict:
    proofs = [r for r in runs if r["status"] in PROOF]
    hits = [r for r in runs if r["value"] is not None and r["value"] == r["reference"]]
    return {
        "trials": len(runs),
        "proofs": len(proofs),
        "infeasible": sum(r["status"] == "infeasible" for r in proofs),
        "unverified_proofs": sum(r["reference"] is None for r in proofs),
        "known_optimum": sum(isinstance(r["reference"], int) for r in runs),
        "hits": len(hits),
        "unknown": sum(r["status"] == "unknown" for r in runs),
        "first_ms": _median(_ms(runs, "first_ns")),
        "hit_ms": _median(_ms(hits, "last_ns")),
        "proof_ms": _median(_ms(proofs, "solve_ns")),
        "mean_setup_ms": mean(_ms(runs, "setup_ns")),
        "mean_solve_ms": mean(_ms(runs, "solve_ns")),
        "mean_total_ms": mean(_ms(runs, "elapsed_ns")),
    }


def _pair(instances: dict, left: str, right: str) -> dict:
    counts = Counter()
    comparable = []
    for arms in instances.values():
        a, b = arms[left], arms[right]
        # Only compare outcomes where both backends have a score or bound.
        sign = 1 if a["maximize"] else -1
        for field, direction in (
            ("proofs", 1),
            ("unknown", -1),
            ("score", sign),
            ("bound", -sign),
        ):
            x, y = a[field], b[field]
            if x is None or y is None:
                counts[field, "missing"] += 1
                continue
            diff = (x - y) * direction
            counts[field, "win" if diff > 0 else "loss" if diff < 0 else "tie"] += 1
        if a["proofs"] == b["proofs"] == a["trials"]:
            comparable.append((a["proof_ms"], b["proof_ms"]))
    row = {
        f"{field}_{outcome}": counts[field, outcome]
        for field in ("proofs", "unknown", "score", "bound")
        for outcome in ("win", "tie", "loss", "missing")
    }
    return {
        "left": left,
        "right": right,
        "models": len(instances),
        **row,
        "both_proved": len(comparable),
        "left_p95_ms": _p95([a for a, _ in comparable]),
        "right_p95_ms": _p95([b for _, b in comparable]),
    }


def _write(path: Path, rows: list[dict]) -> None:
    if rows:
        with path.open("w", newline="") as file:
            writer = csv.DictWriter(file, fieldnames=rows[0].keys())
            writer.writeheader()
            writer.writerows(rows)


def summarize(root: Path, config: dict, groups: dict) -> None:
    """Compare per-model proof counts, scores and bounds without adding raw points."""
    instances = []
    families = defaultdict(dict)
    totals = defaultdict(list)
    for name, (maximize, exact, trials) in groups.items():
        by_arm = defaultdict(list)
        for r in trials:
            r["reference"] = exact
            by_arm[r["ms"], r["arm"]].append(r)
        for (ms, arm), runs in by_arm.items():
            row = {
                "name": name,
                "ms": ms,
                "arm": arm,
                "maximize": maximize,
                "reference": exact,
                "route": " ".join(sorted({r["route"] for r in runs})),
                "score": _median([r["value"] for r in runs if r["value"] is not None]),
                "bound": _median([r["bound"] for r in runs if r["bound"] is not None]),
                **_stats(runs),
            }
            instances.append(row)
            for family in ("all", name.partition("/")[0]):
                families[ms, family].setdefault(name, {})[arm] = row
                totals[ms, family, arm].extend(runs)
    pairs, summary = [], []
    print(
        f"Checked {len(groups)} models and {len(instances) * config['repeats']} trials"
    )
    print("    ms  solver           proofs  unknown  hits/known   unchecked proofs")
    for (ms, family), models in sorted(families.items()):
        for arm in config["arms"]:
            runs = totals[ms, family, arm]
            result = _stats(runs)
            summary.append(
                {
                    "ms": ms,
                    "family": family,
                    "arm": arm,
                    "models": len(models),
                    **result,
                }
            )
            if family == "all":
                print(
                    f"{ms:6d}  {arm:13} {result['proofs']:5}/{len(runs):<5} "
                    f"{result['unknown']:5}   "
                    f"{result['hits']:5}/{result['known_optimum']:<5}   "
                    f"{result['unverified_proofs']:5}"
                )
        for a, b in combinations(config["arms"], 2):
            pairs.append({"ms": ms, "family": family, **_pair(models, a, b)})
    _write(root / "instances.csv", instances)
    _write(root / "summary.csv", summary)
    _write(root / "pairs.csv", pairs)
