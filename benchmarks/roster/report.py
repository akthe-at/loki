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


def distribution(values: list) -> str:
    """Include unfinished observations as censored at the cap."""
    ordered = sorted(inf if v is None else v for v in values)
    if not ordered:
        return "—"
    stats = median(ordered), ordered[ceil(0.95 * len(ordered)) - 1], ordered[-1]
    return "/".join(">" if v == inf else f"{v:.4g}" for v in stats)


def round_metrics(rows: list[dict]) -> str:
    """Aggregate actual round outcomes and cost for one arm."""
    rounds = [a for row in rows for a in row.get("rounds", [])]
    done = sum(a["result"] != "Unknown" for a in rounds)
    exhausted = sum(a["result"] == "Unsat" for a in rounds)
    work = sum(a["work"] for a in rounds)
    gains = done - exhausted
    rate = f"{gains / work:.3g}" if work else "—"
    released = distribution([a["released"] for a in rounds])
    setup = sum(a["setup_ns"] for a in rounds) / 1e6
    return (
        f"{len(rounds)}/{done}/{exhausted}/{len(rounds) - done} | {released} | "
        f"{rate} | {setup:.3f}"
    )


def search_summary(rows: list[dict]) -> str:
    """Compare within input, cap, repeat and seed. Never pool different caps."""
    refs = {(r["name"], r["block"], r["config"]): r for r in rows}
    groups = defaultdict(list)
    for r in rows:
        family = "coverage" if r["name"].endswith("480") else r["name"].split("-")[1]
        cap = f"{r['cap_ms']} ms" if r["cap_ms"] else f"{r['work_limit']} work"
        groups[family, cap, r["config"]].append(r)
    lines = [
        "# Neighborhood trials",
        "",
        "Times in ms. Triples give median/p95/max with > for missing events.",
        "Gain starts at first incumbent. W/T/L ranks quality then proof.",
        "Round counts give attempted/completed/exhausted/interrupted.",
        "Released counts pool rounds. Setup sums all rounds in each row.",
        "",
        "|Family|Cap|Arm|N|Proved|Scores in order|Gaps|vs portfolio|vs CP-SAT|"
        "First|Gain|Best|Proof|RSS KiB|Conflicts|Decisions|Work|Build LNS|"
        "Rounds|Released|Gains/work|Setup|",
        "|" + "---|" * 22,
    ]
    for (family, cap, config), trials in groups.items():
        cells = [
            family,
            cap,
            config,
            len(trials),
            sum(bool(r["proof_ms"]) for r in trials),
        ]
        cells.extend(", ".join(str(r[key]) for r in trials) for key in ("score", "gap"))
        for reference in ("portfolio", "cpsat"):
            pairs = [
                compare(r, refs[k])
                for r in trials
                if (k := (r["name"], r["block"], reference)) in refs
            ]
            cells.append(
                "/".join(str(pairs.count(i)) for i in (1, 0, -1)) if pairs else "—"
            )
        metrics = (
            "first_reported_ms",
            "gain_ms",
            "best_ms",
            "proof_ms",
            "peak_kib",
            "conflicts",
            "decisions",
            "work",
        )
        cells.extend(distribution([r[key] for r in trials]) for key in metrics)
        cells.append(
            distribution(
                [r["lns_build_ns"] / 1e6 for r in trials if "lns_build_ns" in r]
            )
        )
        cells.append(round_metrics(trials))
        lines.append("|" + "|".join(map(str, cells)) + "|")
    return "\n".join(lines) + "\n"


def summary(rows: list[dict]) -> str:
    """Render paired results and individual observations as Markdown."""
    if rows and "config" in rows[0]:
        return search_summary(rows)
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
    rows = [json.loads(s) for s in (root / "trials.jsonl").read_text().splitlines()]
    if "entry" in rows[0]:
        import scorecard

        report = scorecard.render(root, rows)
    else:
        report = summary(rows)
    (root / "report.md").write_text(report)
    print(report.split("## Individual")[0])
