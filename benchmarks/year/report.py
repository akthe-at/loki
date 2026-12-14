"""Check matched year trials and summarize the uninstrumented solve times."""

import csv
import sys
from pathlib import Path
from statistics import median

ARMS = ("native", "counter", "minimum")
SEEDS = range(1, 11)


def read(path: Path) -> dict[tuple[str, int, str], dict[str, str]]:
    """Require one speed and diagnostic record for every seed and arm."""
    with path.open() as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    trials = {(r["build"], int(r["seed"]), r["arm"]): r for r in rows}
    expected = {
        (build, seed, arm)
        for build in ("speed", "diagnostic")
        for seed in SEEDS
        for arm in ARMS
    }
    if trials.keys() != expected or len(rows) != len(expected):
        msg = f"Missing, duplicate or unexpected year trials in {path}"
        raise ValueError(msg)
    for seed in SEEDS:
        for arm in ARMS:
            speed, diag = (trials[b, seed, arm] for b in ("speed", "diagnostic"))
            if any(r["status"] != "Sat" for r in (speed, diag)):
                msg = f"Unsolved year, inspect {path} for seed {seed} {arm}"
                raise ValueError(msg)
            for field in ("decisions", "conflicts", "work"):
                if speed[field] != diag[field]:
                    msg = f"Search diverged on seed {seed}, {arm}, {field}"
                    raise ValueError(msg)
    return trials


def _total_ns(row: dict[str, str]) -> int:
    return int(row["build_ns"]) + int(row["solve_ns"])


def report(path: Path) -> str:
    """Compare speed trials and summarize reason sizes from matched diagnostics."""
    trials = read(path)
    lines = [
        "# Year quota comparison",
        "",
        "Solve seconds including solver construction. All rosters passed validation.",
        "",
        "| Seed | Native | Counter | Minimum only |",
        "|---|---:|---:|---:|",
    ]
    times = {
        a: [int(trials["speed", s, a]["solve_ns"]) / 1e9 for s in SEEDS] for a in ARMS
    }
    for i, seed in enumerate(SEEDS):
        cells = " | ".join(f"{times[a][i]:.4f}" for a in ARMS)
        lines.append(f"| {seed} | {cells} |")
    lines.extend(
        [
            "",
            "Medians across seeds, except wins and pooled literals per 1UIP reason.",
            "",
            "| Arm | Wins vs counter | Solve s | Build ms | Build peak KiB | "
            "Conflicts | Work | Propagated | Literals/reason |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for arm in ARMS:
        runs = [trials["speed", s, arm] for s in SEEDS]
        diag = [trials["diagnostic", s, arm] for s in SEEDS]
        wins = sum(t < c for t, c in zip(times[arm], times["counter"], strict=True))
        reasons = sum(int(r["reasons"]) for r in diag)
        length = sum(int(r["reason_literals"]) for r in diag) / reasons
        lines.append(
            f"| {arm} | {wins if arm != 'counter' else '—'} | "
            f"{median(times[arm]):.4f} | "
            f"{median(int(r['build_ns']) for r in runs) / 1e6:.2f} | "
            f"{median(int(r['build_peak_kib']) for r in runs):g} | "
            f"{median(int(r['conflicts']) for r in runs):.1f} | "
            f"{median(int(r['work']) for r in runs):.1f} | "
            f"{median(int(r['propagated']) for r in diag):.1f} | {length:.2f} |"
        )
    lines.extend(["", "Wins against the full counter including model construction", ""])
    for arm in ("native", "minimum"):
        wins = 0
        for seed in SEEDS:
            candidate = trials["speed", seed, arm]
            reference = trials["speed", seed, "counter"]
            if _total_ns(candidate) < _total_ns(reference):
                wins += 1
        lines.append(f"- {arm} won {wins} of {len(SEEDS)} pairs")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    result = report(directory / "trials.tsv")
    (directory / "report.md").write_text(result)
    print(result)
