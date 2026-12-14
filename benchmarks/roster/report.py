"""Summarize matched pairs and reject incompatible proofs."""

import json
import sys
from collections import defaultdict
from math import ceil, inf
from pathlib import Path
from statistics import median


def compare(a: dict, b: dict) -> int:
    """Rank compatible trials by coverage and proof status."""
    if a["sha256"] != b["sha256"]:
        msg = "unmatched trials"
        raise ValueError(msg)
    for x, y in [(a, b), (b, a)]:
        if x["status"] == "infeasible" and y["witness_id"]:
            msg = f"contradictory verdicts {x['id']} {y['id']}"
            raise ValueError(msg)
        if (
            x["upper"] is not None
            and y["score"] is not None
            and y["score"] > x["upper"]
        ):
            msg = f"contradictory bound {x['id']} {y['id']}"
            raise ValueError(msg)

    def rank(r: dict) -> tuple[tuple, bool]:
        return (
            tuple(-v for v in r["vector"])
            if "vector" in r
            else (r["score"] if r["score"] is not None else -1,),
            r["mode"] != "first" and r["cause"] == "complete",
        )

    return (rank(a) > rank(b)) - (rank(a) < rank(b))


def summary(rows: list[dict]) -> str:
    """Render paired results and individual observations as Markdown."""
    groups = defaultdict(list)
    for i in range(0, len(rows), 2):
        a, b = sorted(rows[i : i + 2], key=lambda r: r["arm"], reverse=True)
        if (a["arm"], b["arm"]) != ("loki", "cpsat"):
            msg = "expected one trial per solver"
            raise ValueError(msg)
        groups[a["split"], a["mode"], a["cap_ms"]].append((a, b, compare(a, b)))
    lines = [
        "# Coverage trials",
        "",
        "Loki wins / ties / losses rank objective quality then proof"
        " (quality alone for first runs). Times in ms."
        " First runs measure discovery of a subsequently checked witness.",
        "",
        "| Set | Mode | Cap | Pairs | W/T/L | Solver"
        " | Finished | Limits | Median | p95 |",
        "|---|---|---:|---:|---|---|---:|---:|---:|---:|",
    ]
    for (split, mode, cap), pairs in groups.items():
        counts = "/".join(str(sum(p[2] == v for p in pairs)) for v in (1, 0, -1))
        for arm in (0, 1):
            runs = [p[arm] for p in pairs]
            key = "first_checked_ms" if mode == "first" else "proof_ms"
            times = sorted(r[key] if r[key] is not None else inf for r in runs)
            n = len(times)
            limits = sum(r["cause"] == "limit" for r in runs)

            def display(t: float, cap: int = cap) -> str:
                return f"{t:.3f}" if t != inf else f">{cap}"

            lines.append(
                f"| {split} | {mode} | {cap} | {n}"
                f" | {counts} | {runs[0]['arm']} | {n - times.count(inf)}"
                f" | {limits} | {display(median(times))}"
                f" | {display(times[ceil(0.95 * n) - 1])} |"
            )
    fields = (
        "id name arm split mode seed cap_ms status score upper "
        "build_ms solve_ms export_ms process_ms peak_kib changed"
    ).split()
    if rows and "variant" in rows[0]:
        fields.extend(
            "vector proven_goals first_score first_reported_ms first_checked_ms "
            "best_ms proof_ms conflicts work root_calls root_prunes "
            "root_rows root_waiting phase_choices lns_tries lns_gains "
            "repair_attempts".split()
        )
    lines.extend(
        [
            "",
            "## Individual trials",
            "",
            "| " + " | ".join(fields) + " |",
            "|" + "---|" * len(fields),
        ]
    )
    for row in rows:
        cells = [row.get(k) for k in fields]
        lines.append(
            "| "
            + " | ".join(
                f"{c:.6g}" if isinstance(c, float) else "—" if c is None else str(c)
                for c in cells
            )
            + " |"
        )
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    root = Path(sys.argv[1])
    report = summary(
        [json.loads(s) for s in (root / "trials.jsonl").read_text().splitlines()]
    )
    (root / "report.md").write_text(report)
    print(report.split("## Individual")[0])
