"""Replay saved repair deltas, or compare solvers on identical frozen subproblems."""

import argparse
import csv
import json
import sys
from collections import Counter
from collections.abc import Iterator
from pathlib import Path
from random import Random
from time import perf_counter as now
from typing import NamedTuple

import ed
import screening
import ties
import trades
import workload
from checks import require
from trade_bench import (
    INDEXED,
    PARTIAL,
    RANKED,
    RECOVER,
    SCREENED,
    SOLVERS,
    SPLIT,
    SPREAD,
    TIES,
    verify,
)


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
    if arm in SCREENED:
        _replay_screens(case, start, bands, row, events)

    def gain(t: float) -> int | None:
        if t < row["setup"]:
            return None
        return sum(
            max(e["gain"], 0) for e in events if e["t"] <= min(t, row["seconds"])
        )

    accepted = [
        e
        for e in events
        if (e["gain"] > 0 or arm == "neutral") and e["t"] <= row["seconds"]
    ]
    final = start.copy()
    for e in accepted:
        for i, p in e["changes"]:
            final[i] = p
    weeks = Counter(
        (p, slot[0] // 168) for p, slot in zip(final, case["slots"], strict=True)
    )
    at_six = [e for e in events if e["t"] <= min(6, row["seconds"])]
    return {
        "run": root.name,
        "seed": seed,
        "sample_seed": row.get("sample_seed", 1),
        "arm": arm,
        "deadline_s": row["seconds"],
        "first_ms": round(stages[0]["ms"]),
        "fair_ms": round(stages[2]["ms"]),
        "setup_ms": round(row["setup"] * 1000),
        "start": row["start"],
        "gain_3s": gain(3),
        "gain_4s": gain(4),
        "gain_5s": gain(5),
        "gain_6s": gain(6),
        "wins_6s": sum(e["gain"] > 0 for e in at_six),
        "screened_6s": sum(e["status"] == "screened" for e in at_six),
        "releases_6s": len(at_six),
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
        "screened": stats.get("screened", 0),
        "recovered": stats.get("recovered", 0),
        "recovered_gain": sum(
            e["gain"]
            for e in events
            if e["status"] == "recovered" and e["t"] <= row["seconds"]
        ),
        "tie_ms": round(sum(e.get("tie_s", 0) for e in events) * 1000, 3),
        "retied": sum(
            bool(e.get("churn_delta") or e.get("full_delta")) for e in accepted
        ),
        "churn_delta": sum(e.get("churn_delta", 0) for e in accepted),
        "full_delta": sum(e.get("full_delta", 0) for e in accepted),
        "full_weeks": sum(n == case["weekly"] for n in weeks.values()),
        "reassignments": sum(len(e["changes"]) for e in accepted),
        "final_changes": sum(p != q for p, q in zip(start, final, strict=True)),
        "screen_ms": round(sum(e.get("screen_s", 0) for e in events) * 1000, 3),
        "index_ms": round(sum(e.get("index_s", 0) for e in events) * 1000, 3),
        "select_ms": (
            round(sum(e["select_s"] for e in events) * 1000, 3)
            if events and "select_s" in events[0]
            else None
        ),
        "wins_per_s": round(stats.get("wins", 0) / row["seconds"], 3),
        "elapsed_ms": round(row["elapsed"] * 1000, 3) if "elapsed" in row else None,
        "last_return_ms": round(events[-1]["t"] * 1000) if events else None,
        "late_ms": round(result["overrun"] * 1000, 2),
    }


def _replay_screens(
    case: dict, start: list, bands: list, row: dict, events: list
) -> None:
    """Rebuild each bound and any subsequent choice between tied optima."""
    arm = row["arm"]
    index = None
    for s, team, released, e in releases(case, start, bands, row, events):
        bound = screening.priced(s, team, released, calendar=True, split=arm in SPLIT)
        require(bound == e["screen_ub"], "screen replay mismatch")
        if arm in RECOVER and bound:
            if index is None:
                index = screening.Index(s, trades.available_points(s))
            value, changes, source = index.recover(team, released)
            if changes and arm in TIES:
                changes, churn, full = ties.choose(
                    s, released, changes, value, flexible=arm in SPREAD
                )
                require(
                    (churn, full) == (e["churn_delta"], e["full_delta"]),
                    "tie score drift",
                )
            require(
                value == bound
                and source == e.get("source")
                and bool(changes) == (e["status"] == "recovered")
                and (not changes or [list(pair) for pair in changes] == e["changes"]),
                "recovery replay mismatch",
            )


def releases(
    case: dict, start: list, bands: list, row: dict, events: list
) -> Iterator[tuple]:
    """Regenerate the targeted sequence against the evolving verified incumbent."""
    s = workload.Schedule(case, start, bands)
    rng = Random(row.get("sample_seed", 1))  # noqa: S311 - selection replay
    arm = row["arm"]
    scores = trades.available_points(s) if arm in INDEXED else None
    reference = Random(row.get("sample_seed", 1)) if arm in RANKED else None  # noqa: S311 - exact baseline
    size, count = row["size"], row["count"]
    for e in events:
        team, released = trades.select(
            s,
            rng,
            size,
            count,
            targeted=True,
            scores=scores,
            partial=arm in PARTIAL,
        )
        if reference is not None:
            expected = trades.select(s, reference, size, count, targeted=True)
            require((team, released) == expected, "ranking changed release")
        require(
            all(i in released and p in team for i, p in e["changes"]), "wrong release"
        )
        yield s, team, released, e
        if e["gain"] > 0 and e["t"] <= row["seconds"]:
            for i, p in e["changes"]:
                s.move(i, p)
    if reference is not None:
        require(rng.getstate() == reference.getstate(), "ranking changed random draws")


def audit(root: Path, row: dict) -> list:
    """Evaluate screens offline on an unscreened solver's exact releases."""
    replay(root, row)
    seed, arm = row["seed"], row["arm"]
    case = ed.generate(seed)
    start = json.loads((root / f"{seed}.json").read_text())["stages"][-1]["roster"]
    events = json.loads((root / f"{seed}-{arm}.json").read_text())
    levels = {
        "eligible": (screening.independent, {"rest": False}),
        "fixed": (screening.independent, {"rest": True}),
        "workload": (screening.priced, {"calendar": False}),
        "calendar": (screening.priced, {"calendar": True}),
        "split": (screening.priced, {"calendar": True, "split": True}),
    }
    stats = {level: Counter() for level in levels}
    for s, team, released, e in releases(
        case, start, workload.targets(case), row, events
    ):
        if e["t"] > row["seconds"]:
            break
        for level, (check, options) in levels.items():
            v = stats[level]
            begin = now()
            bound = check(s, team, released, **options)
            v["ms"] += 1000 * (now() - begin)
            require(bound >= max(0, e["gain"]), "screen rejected a known gain")
            v["calls"] += 1
            v["skips"] += bound == 0
            v["wins"] += e["gain"] > 0
            if e["status"] == "optimal":
                v["proofs"] += 1
                v["no_gain"] += e["gain"] == 0
                v["caught"] += bound == 0
                v["tight"] += bound == e["gain"]
    return [
        {
            "run": root.name,
            "seed": seed,
            "sample_seed": row.get("sample_seed", 1),
            "arm": arm,
            "level": level,
            "ms": round(v["ms"], 3),
            **{
                k: v[k]
                for k in (
                    "calls",
                    "skips",
                    "wins",
                    "proofs",
                    "no_gain",
                    "caught",
                    "tight",
                )
            },
        }
        for level, v in stats.items()
    ]


def frozen(
    root: Path,
    n: int,
    *,
    audit_bounds: bool = False,
    split: bool = False,
    recover: bool = False,
) -> list:
    """Hold all incumbents fixed to isolate per-neighborhood outcomes and costs."""
    from ortools.sat.python import cp_model  # noqa: F401 - warm adapters

    require(not recover or (audit_bounds and split), "recovery requires a split audit")
    rows = []
    for path in sorted(root.glob("[0-9]*.json")):
        if not path.stem.isdecimal():
            continue
        data = json.loads(path.read_text())
        rows.extend(
            _frozen_seed(
                root, data, n, audit_bounds=audit_bounds, split=split, recover=recover
            )
        )
    return rows


class FrozenScreen(NamedTuple):
    """Certificate and costs on one shared release before any backend runs."""

    bound: int | None = None
    screen_ms: float = 0.0
    recovery_ms: float = 0.0
    recovered: tuple = ()

    def record(self, stats: Counter, ms: float, status: str, changes: list) -> None:
        """Count avoided solves for zero and positive certificates separately."""
        stats["ms"] += ms
        stats[status] += 1
        stats["screen_ms"] += self.screen_ms
        stats["recovery_ms"] += self.recovery_ms
        if self.recovered:
            stats["recovered"] += 1
            stats["recovered_gain"] += self.bound
            stats["saved_ms"] += ms
            stats["proved_recovered"] += status == "optimal"
            stats["same_assignment"] += dict(changes) == dict(self.recovered)
        if self.bound == 0:
            stats["avoided_ms"] += ms
            stats["skips"] += 1
            stats["confirmed"] += status == "optimal"


def _audit_release(
    s: workload.Schedule,
    team: list,
    released: set,
    index: screening.Index | None,
    start_points: int,
    j: int,
    *,
    recover: bool,
) -> FrozenScreen:
    """Alternate timing order and check any recovered optimum on the full roster."""
    recovered = []
    recovery_ms = 0.0
    order = (j % 2, 1 - j % 2) if recover else (0,)
    for attempt in order:
        begin = now()
        if attempt:
            value, recovered, _ = index.recover(team, released)
            recovery_ms = 1000 * (now() - begin)
        else:
            bound = (
                index.priced(team, released, split=True)
                if index is not None
                else screening.priced(s, team, released, calendar=True)
            )
            screen_ms = 1000 * (now() - begin)
    if index is not None:
        require(
            bound == screening.priced(s, team, released, calendar=True, split=True),
            "frozen screen mismatch",
        )
    if recover:
        require(value == bound, "recovery changed certificate")
    if recovered:
        proposal = s.roster.copy()
        for i, p in recovered:
            require(i in released and p in team, "wrong recovered release")
            proposal[i] = p
        check = workload.measure(s.case, proposal, s.bands)
        require(
            check["penalty"] == 0 and check["points"] - start_points == bound > 0,
            "invalid recovered repair",
        )
    return FrozenScreen(bound, screen_ms, recovery_ms, tuple(recovered))


def _frozen_seed(
    root: Path, data: dict, n: int, *, audit_bounds: bool, split: bool, recover: bool
) -> list:
    rows = []
    require(
        not recover or (data["size"] == 4 and data["count"] <= 8),
        "recovery requires four physicians and up to eight jobs each",
    )
    case = ed.generate(data["seed"])
    bands = workload.targets(case)
    start = data["stages"][-1]["roster"]
    score = workload.measure(case, start, bands)
    require(score["penalty"] == 0 and score["points"] == data["start"], "invalid start")
    s = workload.Schedule(case, start, bands)
    rng = Random(data.get("sample_seed", 1))  # noqa: S311 - same sample for every solver
    begin = now()
    scores = trades.available_points(s) if audit_bounds and split else None
    index = screening.Index(s, scores) if scores is not None else None
    index_ms = 1000 * (now() - begin)
    stats = {arm: Counter() for arm in SOLVERS}
    with trades.batch(root, data["ms"], direct=False) as worker:
        for j in range(n):
            team, released = trades.select(
                s,
                rng,
                data["size"],
                data["count"],
                targeted=True,
                scores=scores if recover else None,
                partial=recover,
            )
            gains = [0]
            bounds = []
            screen = FrozenScreen()
            if audit_bounds:
                screen = _audit_release(
                    s, team, released, index, data["start"], j, recover=recover
                )
                bounds.append(screen.bound)
                if screen.recovered:
                    gains.append(screen.bound)
            for arm in SOLVERS[j % 3 :] + SOLVERS[: j % 3]:
                begin = now()
                changes, status, ub = trades.repair(
                    s, team, released, arm, root, data["ms"], worker
                )
                ms = 1000 * (now() - begin)
                screen.record(stats[arm], ms, status, changes)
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
            if bounds:
                require(max(gains) <= min(bounds), "contradictory local bound")
    keys = ("screen_ms", "avoided_ms", "skips", "confirmed") if audit_bounds else ()
    if recover:
        keys += (
            "recovery_ms",
            "recovered",
            "recovered_gain",
            "saved_ms",
            "proved_recovered",
            "same_assignment",
        )
    for arm, v in stats.items():
        rows.append(
            {
                "seed": data["seed"],
                "sample_seed": data.get("sample_seed", 1),
                **(
                    {
                        "index_ms": round(index_ms, 3),
                        "screen": "recover" if recover else "split",
                    }
                    if index is not None
                    else {}
                ),
                "arm": arm,
                "mean_ms": round(v["ms"] / n, 3),
                **{k: round(v[k], 3) for k in keys},
                **{k: v[k] for k in ("optimal", "feasible", "unknown", "gain")},
            }
        )
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", type=Path, nargs="+")
    parser.add_argument("--frozen", type=int, default=0)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument(
        "--split",
        action="store_true",
        help="audit indexed split certificates on frozen releases",
    )
    parser.add_argument(
        "--recover",
        action="store_true",
        help="compare split and recovery on identical frozen partial releases",
    )
    args = parser.parse_args()
    if args.recover and not (args.audit and args.split and args.frozen > 0):
        parser.error("--recover requires --audit --split --frozen N")
    if args.split and not (args.audit and args.frozen):
        parser.error("--split requires --audit --frozen N")
    output = []
    for directory in args.roots:
        if args.frozen:
            output.extend(
                frozen(
                    directory,
                    args.frozen,
                    audit_bounds=args.audit,
                    split=args.split,
                    recover=args.recover,
                )
            )
        elif args.audit:
            for line in (directory / "results.jsonl").read_text().splitlines():
                row = json.loads(line)
                if row["arm"] in SOLVERS:
                    output.extend(audit(directory, row))
        else:
            output.extend(
                replay(directory, json.loads(line))
                for line in (directory / "results.jsonl").read_text().splitlines()
            )
    if not output:
        parser.error("no applicable trials in the supplied directories")
    writer = csv.DictWriter(sys.stdout, fieldnames=list(output[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(output)
