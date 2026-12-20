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
import pricing
import screening
import ties
import trades
import workload
from checks import require
from trade_bench import (
    ANCHORED,
    INDEXED,
    PARTIAL,
    PRICED,
    RANKED,
    RECOVER,
    SCREENED,
    SOLVERS,
    SPLIT,
    SPREAD,
    STABLE,
    TIES,
    restoration_release,
    verify,
)


def replay(root: Path, row: dict, *, duration_bound: bool = False) -> dict:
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
    extra = {}
    if duration_bound:
        upper = None
        if arm in PRICED and events:
            upper = pricing.check(case, bands, events[0]["prices"], duration=True)
            require(
                row["final"] <= upper <= result["upper"], "invalid duration certificate"
            )
        extra = {
            "duration_upper": upper,
            "duration_gap": None if upper is None else upper - row["final"],
        }
    stats = result["stats"]
    opportunities = (
        _replay_screens(case, start, bands, row, events)
        if arm in SCREENED
        else Counter()
    )

    def gain(t: float) -> int | None:
        if t < row["setup"]:
            return None
        return sum(
            max(e["gain"], 0) for e in events if e["t"] <= min(t, row["seconds"])
        )

    accepted = [
        e
        for e in events
        if (e["gain"] > 0 or arm == "neutral" or e["status"] == "polish")
        and e["t"] <= row["seconds"]
    ]
    final = start.copy()
    for e in accepted:
        for i, p in e["changes"]:
            final[i] = p
    weeks = Counter(
        (p, slot[0] // 168) for p, slot in zip(final, case["slots"], strict=True)
    )
    at_six = [e for e in events if e["t"] <= min(6, row["seconds"])]
    on_time = [e for e in events if e["t"] <= row["seconds"]]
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
        **extra,
        "global_upper": result.get("upper"),
        "global_gap": result["upper"] - row["final"] if "upper" in result else None,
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
        "restored": sum(e["tie_after"] for e in on_time if e["status"] == "polish"),
        "polish_ms": round(1000 * sum(e.get("polish_s", 0) for e in events), 3),
        "tie_optimal": sum(e.get("tie_status") == "optimal" for e in on_time),
        "tie_timeouts": sum(e.get("tie_status") == "timeout" for e in on_time),
        "tie_ms": round(sum(e.get("tie_s", 0) for e in events) * 1000, 3),
        "retied": sum(
            bool(e.get("churn_delta") or e.get("full_delta")) for e in accepted
        ),
        "churn_delta": sum(e.get("churn_delta", 0) for e in accepted),
        "full_delta": sum(e.get("full_delta", 0) for e in accepted),
        "full_weeks": sum(n == case["weekly"] for n in weeks.values()),
        "reassignments": sum(len(e["changes"]) for e in accepted),
        "final_changes": sum(p != q for p, q in zip(start, final, strict=True)),
        **{
            k: opportunities[k]
            for k in (
                "targets",
                "few_options",
                "transfers",
                "returns",
                "exchanges",
                "upgrades",
                "scarce_upgrades",
                "initial_scarce",
                "scarce_gain",
            )
        },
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


def _options(s: workload.Schedule, i: int) -> set[int]:
    """Recount compatible improvements without consulting the selector cache."""
    occupied = {s.roster[j] for j in s.conflicts[i]}
    return {
        q
        for q in s.eligible[i] - occupied
        if s.points[i][q] > s.points[i][s.roster[i]]
        and s.weeks[q][s.week[i]] < s.case["weekly"]
    }


def _record_target(
    s: workload.Schedule, released: set, e: dict, stats: Counter
) -> None:
    """Count on-time proposals and distinguish requested from realized trades."""
    changes = dict(e["changes"]) if e["gain"] > 0 else {}
    if e.get("target"):
        i, q, n, back = e["target"]
        choices = _options(s, i)
        require(
            i in released and q in choices and n == len(choices),
            "invalid scarcity target",
        )
        stats["targets"] += 1
        stats["few_options"] += n <= 3
        stats["transfers"] += changes.get(i) == q
        if back is not None:
            p = s.roster[i]
            require(
                back in released
                and s.roster[back] == q
                and s.attrs[i] == s.attrs[back]
                and s.fits(p, back, i),
                "invalid return job",
            )
            stats["returns"] += 1
            stats["exchanges"] += changes.get(i) == q and changes.get(back) == p
    for j, r in changes.items():
        if s.points[j][r] > s.points[j][s.roster[j]]:
            stats["upgrades"] += 1
            stats["scarce_upgrades"] += 1 <= len(_options(s, j)) <= 3


def _replay_screens(
    case: dict, start: list, bands: list, row: dict, events: list
) -> Counter:
    """Rebuild each bound and any subsequent choice between tied optima."""
    arm = row["arm"]
    index = None
    opportunities = Counter()
    scarce = None
    for s, team, released, e in releases(case, start, bands, row, events):
        if scarce is None:
            scarce = {i for i in range(len(start)) if 1 <= len(_options(s, i)) <= 3}
            opportunities["initial_scarce"] = len(scarce)
        if e["status"] == "polish":
            require(e["tie_before"] == 0, "invalid restoration start")
            continue
        bound = screening.priced(s, team, released, calendar=True, split=arm in SPLIT)
        require(bound == e["screen_ub"], "screen replay mismatch")
        if e["t"] <= row["seconds"]:
            _record_target(s, released, e, opportunities)
            if e["gain"] > 0:
                opportunities["scarce_gain"] += sum(
                    s.points[i][q] - s.points[i][s.roster[i]]
                    for i, q in e["changes"]
                    if i in scarce
                )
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

    return opportunities


def _check_primary(arm: str, e: dict, released: set, team: list) -> None:
    if arm == STABLE and e["status"] == "optimal" and e["gain"] > 0:
        require(
            all(i in released and p in team for i, p in e["primary"])
            and e["tie_before"] == len(released) - len(e["primary"])
            and e["tie_after"] == len(released) - len(e["changes"]),
            "invalid primary witness",
        )


def releases(
    case: dict, start: list, bands: list, row: dict, events: list
) -> Iterator[tuple]:
    """Regenerate the targeted sequence against the evolving verified incumbent."""
    s = workload.Schedule(case, start, bands)
    rng = Random(row.get("sample_seed", 1))  # noqa: S311 - selection replay
    arm = row["arm"]
    scores = trades.available_points(s) if arm in INDEXED else None
    scarcity = (
        trades.Scarcity(s, scores, policy=arm.split("-")[1])
        if arm in ANCHORED
        else None
    )
    if arm in PRICED and events:
        prices = pricing.Prices(s, events[0]["prices"])
        require(prices.upper == row["upper"], "global certificate mismatch")
        scarcity = pricing.Selector(s, scores, prices)
    reference = Random(row.get("sample_seed", 1)) if arm in RANKED else None  # noqa: S311 - exact baseline
    size, count = row["size"], row["count"]
    restore_rng = Random(row.get("sample_seed", 1))  # noqa: S311 - separate replay
    for e in events:
        if e["status"] == "polish":
            changed = {i for i, p in enumerate(s.roster) if start[i] != p}
            team, released = restoration_release(s, start, changed, restore_rng, count)
        elif scarcity is not None:
            team, released, target = scarcity.select(rng, count)
            require(target == e["target"], "scarcity target drift")
        else:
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
        _check_primary(arm, e, released, team)
        yield s, team, released, e
        if (e["gain"] > 0 or e["status"] == "polish") and e["t"] <= row["seconds"]:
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
    priced: bool = False,
) -> list:
    """Hold all incumbents fixed to isolate per-neighborhood outcomes and costs."""
    from ortools.sat.python import cp_model  # noqa: F401 - warm adapters

    require(not priced or recover, "pricing requires the recovery audit")
    require(not recover or (audit_bounds and split), "recovery requires a split audit")
    rows = []
    for path in sorted(root.glob("[0-9]*.json")):
        if not path.stem.isdecimal():
            continue
        data = json.loads(path.read_text())
        rows.extend(
            _frozen_seed(
                root,
                data,
                n,
                audit_bounds=audit_bounds,
                split=split,
                recover=recover,
                priced=priced,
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


def _frozen_sampler(
    s: workload.Schedule, data: dict, *, indexed: bool, recover: bool, priced: bool
) -> tuple:
    """Prepare each frozen sampling stream without timing certificate replay."""
    rng = Random(data.get("sample_seed", 1))  # noqa: S311 - same sample for every solver
    begin = now()
    scores = trades.available_points(s) if indexed else None
    index = screening.Index(s, scores) if scores is not None else None
    selector = None
    if priced:
        prices = pricing.Prices(s, pricing.estimate(s))
        selector = pricing.Selector(s, scores, prices)
    index_ms = 1000 * (now() - begin)
    if priced:
        require(
            prices.upper == pricing.check(s.case, s.bands, prices.prices),
            "invalid global bound",
        )

    def sample() -> tuple:
        if selector is not None:
            team, released, _ = selector.select(rng, data["count"])
            return team, released
        return trades.select(
            s,
            rng,
            data["size"],
            data["count"],
            targeted=True,
            scores=scores if recover else None,
            partial=recover,
        )

    return sample, index, index_ms, [prices.upper - data["start"]] if priced else []


def _frozen_seed(
    root: Path,
    data: dict,
    n: int,
    *,
    audit_bounds: bool,
    split: bool,
    recover: bool,
    priced: bool = False,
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
    sample, index, index_ms, global_bounds = _frozen_sampler(
        s, data, indexed=audit_bounds and split, recover=recover, priced=priced
    )
    stats = {arm: Counter() for arm in SOLVERS}
    with trades.batch(root, data["ms"], direct=False) as worker:
        for j in range(n):
            team, released = sample()
            gains = [0]
            bounds = global_bounds.copy()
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
    label = "recover" if recover else "split"
    for arm, v in stats.items():
        rows.append(
            {
                "seed": data["seed"],
                "sample_seed": data.get("sample_seed", 1),
                **(
                    {
                        "index_ms": round(index_ms, 3),
                        "screen": "priced" if priced else label,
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
    parser.add_argument(
        "--priced",
        action="store_true",
        help="use workload prices in the frozen recovery audit",
    )
    parser.add_argument(
        "--duration-bound",
        action="store_true",
        help="check an extra integer workload upper bound on priced live runs",
    )
    args = parser.parse_args()
    if args.duration_bound and (args.audit or args.frozen):
        parser.error("--duration-bound applies to live replay")
    if args.priced and not args.recover:
        parser.error("--priced requires --recover")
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
                    priced=args.priced,
                )
            )
        elif args.audit:
            for line in (directory / "results.jsonl").read_text().splitlines():
                row = json.loads(line)
                if row["arm"] in SOLVERS:
                    output.extend(audit(directory, row))
        else:
            output.extend(
                replay(directory, json.loads(line), duration_bound=args.duration_bound)
                for line in (directory / "results.jsonl").read_text().splitlines()
            )
    if not output:
        parser.error("no applicable trials in the supplied directories")
    writer = csv.DictWriter(sys.stdout, fieldnames=list(output[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(output)
