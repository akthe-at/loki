"""Run paired ED workload experiments with the championship adapters."""

import argparse
import json
from pathlib import Path
from time import perf_counter

import ed
import opb
import runner
import workload
from cases import digest
from checks import require


def lock(path: Path, case: dict, assignments: list, bands: list) -> None:
    """Append the achieved workload bounds to the ordinary preference model."""
    header, *rows = path.read_text().splitlines()
    people = [[] for _ in bands]
    for x, (i, p) in enumerate(assignments, 1):
        people[p].append((x, workload.attributes(case["slots"][i])))
    for work, band in zip(people, bands, strict=True):
        for k, (lo, hi) in enumerate(band):
            for sign, rhs in [(1, lo), (-1, -hi)]:
                terms = " ".join(f"{sign * a[k]} x{x}" for x, a in work if a[k])
                if terms:
                    rows.append(f"{terms} >= {rhs} ;")
                else:
                    require(rhs <= 0, "impossible workload")
    header = f"* #variable= {len(assignments)} #constraint= {len(rows) - 1}"
    path.write_text("\n".join([header, *rows, ""]))


def construct(case: dict, mode: str, begin: float) -> list:
    """Capture common feasible starts and intermediate rosters for validation."""
    roster = case["greedy"]
    stages = []

    def record(stage: str) -> None:
        stages.append(
            {
                "stage": stage,
                "ms": 1000 * (perf_counter() - begin),
                "roster": roster.copy(),
            }
        )

    record("greedy")
    if mode in ("fair", "repair"):
        bands = workload.targets(case)
        schedule = workload.Schedule(case, roster, bands)
        roster = schedule.roster
        schedule.repair()
        record("pairs")
        for _ in range(3):
            schedule.bundles()
            schedule.repair(200)
            if all(schedule.penalty(p, x) == 0 for p, x in enumerate(schedule.loads)):
                break
        record("fair")
        if mode == "repair":
            return stages
        schedule.bands = workload.envelope(schedule.loads, bands)
        for step, span in enumerate((1, 4, 1, 1, 1, 4, 26)):
            schedule.flexible(span, neutral=2 <= step <= 4)
            record(f"pass-{step + 1}")
    else:
        for _ in range(3):
            roster = ed.exchange(
                dict(case, greedy=roster), preserve_load=mode == "balanced"
            )
        record(mode)
    return stages


def achieved(case: dict, stages: list, bands: list) -> list:
    """Derive per-physician limits from the independently checked phase boundary."""
    roster = next(s["roster"] for s in stages if s["stage"] == "fair")
    report = ed.verify(dict(case, optimize=False), roster, None)
    loads = [[load[k] for k in workload.DIMENSIONS] for load in report["loads"]]
    return workload.envelope(loads, bands)


def check_witness(
    case: dict,
    assignments: list,
    bits: list,
    cost: int,
    bands: list,
    allowed: list | None,
) -> dict:
    """Check the schedule and individual deviations independently of OPB."""
    roster = [None] * len(case["slots"])
    for x in bits:
        i, p = assignments[x - 1]
        require(roster[i] is None, "multiple physicians for a shift")
        roster[i] = p
    score = workload.measure(case, roster, bands)
    require(score["points"] == -cost, "preference mismatch")
    if allowed is not None:
        require(
            workload.measure(case, roster, allowed)["penalty"] == 0, "fairness lost"
        )
    return score


def trial(root: Path, seed: int, mode: str, arms: list, cap: int) -> None:
    """Run one paired block and check all starts and solver witnesses."""
    name = f"{seed}-{mode}-full-ordinary"
    begin = perf_counter()
    case = ed.generate(seed)
    stages = construct(case, mode, begin)
    start = stages[-1]["roster"]
    bands = workload.targets(case)
    base = workload.measure(case, start, bands)
    path = root / f"{name}.opb"
    ed.write(root, name, dict(case, greedy=start), "ed-points")
    assignments = json.loads((root / f"{name}.json").read_text())["assignments"]
    allowed = achieved(case, stages, bands) if mode in ("fair", "repair") else None
    if allowed is not None:
        lock(path, case, assignments, allowed)
    setup = 1000 * (perf_counter() - begin)
    for stage in stages:
        stage.update(workload.measure(case, stage["roster"], bands))
    (root / f"{name}.stages").write_text(json.dumps(stages))
    problem = opb.read(path)
    opb.verify(
        problem,
        list(map(int, (root / f"{name}.hints").read_text().split())),
        -base["points"],
    )
    model_hash = digest(path)
    for arm in arms:
        job = {
            "id": f"{seed}-{mode}-{arm}",
            "name": name,
            "arm": "loki" if arm.startswith("priority") else "cpsat",
            "strategy": arm,
            "split": "ed-balanced",
            "mode": "hints",
            "cap_ms": cap,
            "seed": 1,
            "profile": "default",
            "config": "portfolio",
            "group": "",
            "trace": False,
            "work_limit": 0,
        }
        timing = runner.run(root, job, len(assignments))
        stats, events, bits, cost, bound = runner.decode(
            (root / (job["id"] + ".txt")).read_text()
        )
        require(
            stats["status"] != "infeasible", "checked start rules out infeasibility"
        )
        final = None
        if bits is not None:
            opb.verify(problem, bits, cost)
            final = check_witness(case, assignments, bits, cost, bands, allowed)
            require(-bound >= max(-cost, base["points"]), "invalid bound")
        row = dict(
            seed=seed,
            mode=mode,
            arm=arm,
            cap=cap,
            sha256=model_hash,
            start=base,
            final=final,
            setup_ms=setup,
            end_ms=setup + timing["process_ms"],
            events=events,
            upper=-bound if bits else None,
            **timing,
            **{
                k: stats[k]
                for k in (
                    "status",
                    "first_reported_ms",
                    "build_ms",
                    "solve_ms",
                    "lns_tries",
                    "lns_gains",
                )
            },
        )
        with (root / "results.jsonl").open("a") as out:
            print(json.dumps(row), file=out)
        print(
            job["id"],
            base["points"],
            final,
            stats["first_reported_ms"],
            row["upper"],
            flush=True,
        )


def main() -> None:
    """Rotate solver order across seeds and constructions."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("seeds", nargs="+", type=int)
    parser.add_argument(
        "--modes",
        nargs="+",
        choices=["exchange", "balanced", "fair", "repair"],
        default=["exchange", "balanced", "fair"],
    )
    parser.add_argument("--cap", type=int, default=5000)
    parser.add_argument(
        "--standard",
        action="store_true",
        help="Use championship priority, matched and native profiles",
    )
    args = parser.parse_args()
    if (
        args.cap <= 0
        or len(set(args.seeds)) != len(args.seeds)
        or len(set(args.modes)) != len(args.modes)
    ):
        parser.error("use a positive cap, unique seeds and unique modes")
    args.root.mkdir(parents=True)
    arms = ["priority", "matched", "native"]
    if not args.standard:
        arms = [f"{arm}-direct" for arm in arms]
    for i, seed in enumerate(args.seeds):
        for j, mode in enumerate(args.modes):
            offset = (i + j) % 3
            trial(args.root, seed, mode, arms[offset:] + arms[:offset], args.cap)


if __name__ == "__main__":
    main()
