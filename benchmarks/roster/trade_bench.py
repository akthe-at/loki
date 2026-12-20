"""Anytime comparison starting from the same checked ED workload optimum."""

import argparse
import json
import subprocess
from collections import Counter
from contextlib import nullcontext
from pathlib import Path
from random import Random
from time import perf_counter as now

import durations
import ed
import packed_tree
import pricing
import quick
import runner
import screening
import ties
import trades
import workload
from checks import require
from workload_bench import construct, lock

SOLVERS = ("loki", "matched", "native")
DIRECT = tuple(f"{arm}-direct" for arm in SOLVERS)
RANKED = tuple(f"{arm}-ranked" for arm in SOLVERS)
FAST = tuple(f"{arm}-fast" for arm in SOLVERS)
SPREAD = tuple(f"{arm}-spread" for arm in SOLVERS)
TIES = SPREAD + tuple(f"{arm}-churn" for arm in SOLVERS)
ANCHORED = tuple(
    f"{arm}-{policy}" for arm in SOLVERS for policy in ("open", "scarce", "return")
)
GUIDED = "loki-priced-guided"
PROJECTED = "loki-priced-projected"
TREE = "loki-priced-tree"
COUNTS = {
    "loki-priced-counts": "tree-counts",
    "matched-priced-counts": "matched-counts",
    "native-priced-counts": "native-counts",
}
TREE_ARMS = (TREE, "loki-priced-counts")
STABLE = "loki-priced-stable"
POLISH = "loki-priced-polish"
QUICK = tuple(f"{arm}-priced-quick" for arm in SOLVERS)
PACKED = ("loki-priced-packed", STABLE, POLISH, QUICK[0])
POLISH_SECONDS = 0.3
PRICED = (
    *(f"{arm}-priced" for arm in SOLVERS),
    GUIDED,
    PROJECTED,
    TREE,
    *COUNTS,
    *PACKED,
    *QUICK[1:],
)
RECOVER = tuple(f"{arm}-recover" for arm in SOLVERS) + TIES + ANCHORED + PRICED
SPLIT = tuple(f"{arm}-split" for arm in SOLVERS) + RECOVER
COMPACT = FAST + SPLIT
PARTIAL = tuple(f"{arm}-partial" for arm in SOLVERS) + COMPACT
INDEXED = RANKED + PARTIAL
SCREENED = tuple(f"{arm}-bound" for arm in SOLVERS) + INDEXED
ARMS = ("neutral", "three", "four", "bundle", "random", *SOLVERS)


def step(
    s: workload.Schedule,
    arm: str,
    rng: Random,
    root: Path,
    size: int,
    count: int,
    ms: int,
    worker: subprocess.Popen | None,
    event: dict,
    scores: list[list[int]] | None = None,
    index: screening.Index | None = None,
    scarcity: trades.Scarcity | pricing.Selector | None = None,
) -> tuple:
    """Return proposed changes plus local solve status and possible gain."""
    if arm == "neutral":
        old = s.roster.copy()
        s.flexible(1, neutral=True)
        return [(i, p) for i, p in enumerate(s.roster) if p != old[i]], "pass", None
    if arm in ("three", "four"):
        jobs = rng.sample(range(len(s.roster)), 45)
        return trades.cycles(s, jobs, 3 if arm == "three" else 4), "pass", None
    before = now()
    if scarcity is not None:
        team, released, event["target"] = scarcity.select(rng, count)
    else:
        team, released = trades.select(
            s,
            rng,
            size,
            count,
            targeted=arm != "random",
            scores=scores,
            partial=arm in PARTIAL,
        )
    if arm == "bundle":
        return trades.bundle(s, *team[:2]), "pass", None
    project = arm == PROJECTED
    options = {"suggestion": {}} if arm in (GUIDED, PROJECTED) else {}
    if arm in SCREENED:
        event["select_s"] = now() - before
        before = now()
        bound, changes, source = _screen(s, arm, team, released, index, options)
        event["screen_s"] = now() - before
        event["screen_ub"] = bound
        if bound == 0:
            return [], "screened", 0
        if source is not None:
            return _recovered(s, arm, released, changes, bound, source, event)
        if arm in PACKED:
            options = {
                "reference": s.roster if arm == STABLE else None,
                "telemetry": event,
            }
        arm = _backend(arm)
    return trades.repair(
        s,
        team,
        released,
        "loki" if arm == "random" else arm,
        root,
        ms,
        worker,
        **options,
        **({"project": True} if project else {}),
    )


def _screen(
    s: workload.Schedule,
    arm: str,
    team: list,
    released: set,
    index: screening.Index | None,
    options: dict,
) -> tuple:
    if arm in RECOVER:
        require(index is not None, "missing recovery index")
        return index.recover(team, released, **options)
    if index is not None:
        return index.priced(team, released, split=arm in SPLIT), [], None
    return screening.priced(s, team, released, calendar=True), [], None


def _backend(arm: str) -> str:
    if arm in PACKED:
        return "packed-counts"
    return "tree" if arm == TREE else COUNTS.get(arm, arm.split("-", 1)[0])


def _recovered(
    s: workload.Schedule,
    arm: str,
    released: set,
    changes: list,
    bound: int,
    source: str,
    event: dict,
) -> tuple:
    """Charge optional tie-breaking separately from certifying the gain."""
    if arm in TIES:
        before = now()
        changes, churn, full = ties.choose(
            s, released, changes, bound, flexible=arm in SPREAD
        )
        event.update(tie_s=now() - before, churn_delta=churn, full_delta=full)
    event["source"] = source
    return changes, "recovered", bound


def whole(case: dict, start: list, bands: list, root: Path, end: float) -> tuple:
    """Run the original locked model with generic priority-direct LNS."""
    name = "whole-full-ordinary"
    ed.write(root, name, dict(case, greedy=start), "ed-points")
    pairs = json.loads((root / f"{name}.json").read_text())["assignments"]
    lock(root / f"{name}.opb", case, pairs, bands)
    # Leave time for process startup, OPB parsing, export and integration.
    ms = int((end - now()) * 1000) - 350
    if ms <= 0:
        return [], "unknown", 0, None
    job = {
        "name": name,
        "id": "whole",
        "arm": "loki",
        "strategy": "priority-direct",
        "split": "ed-balanced",
        "mode": "hints",
        "cap_ms": ms,
        "seed": 1,
        "profile": "default",
        "config": "portfolio",
        "group": "",
        "trace": False,
        "work_limit": 0,
    }
    runner.run(root, job, len(pairs))
    stats, _, bits, cost, bound = runner.decode((root / "whole.txt").read_text())
    if bits is None:
        require(stats["status"] == "unknown", "lost full start")
        return [], "unknown", 0, None
    chosen = [pairs[x - 1] for x in bits]
    require(len(chosen) == len(start) == len(dict(chosen)), "whole coverage")
    points = workload.measure(case, start, bands)["points"]
    return (
        [(i, p) for i, p in chosen if start[i] != p],
        stats["status"],
        -cost - points,
        -bound - points,
    )


def restoration_release(
    s: workload.Schedule, start: list, changed: set, rng: Random, count: int
) -> tuple:
    """Link current owners to former owners, releasing only changed shifts."""
    i = rng.choice(sorted(changed))
    team = [s.roster[i], start[i]]
    while len(team) < 4:
        linked = [
            start[j]
            for p in team
            for j in sorted(s.work[p] & changed)
            if start[j] not in team
        ]
        team.append(rng.choice(linked or sorted(set(range(len(s.work))) - set(team))))
    released = set()
    for p in team:
        jobs = sorted(s.work[p] & changed)
        rng.shuffle(jobs)
        jobs.sort(key=lambda j: start[j] not in team)
        released.update(jobs[:count])
    return team, released


def _polish(
    s: workload.Schedule,
    start: list,
    args: argparse.Namespace,
    events: list,
    end: float,
    arm: str,
) -> None:
    """Spend at most the reserved time on equal-score restorations."""
    if arm != POLISH or not events or events[-1]["t"] > args.seconds:
        return
    until = min(end, now() + POLISH_SECONDS)
    rng = Random(args.sample_seed)  # noqa: S311 - independent replayable sequence
    changed = {i for i, p in enumerate(s.roster) if p != start[i]}
    while changed and now() < until:
        begin = now()
        team, released = restoration_release(s, start, changed, rng, args.count)
        event = {"status": "polish", "gain": 0, "ub": None, "select_s": now() - begin}
        problem = trades.model(s, team, released)
        problem[3].extend(durations.bounds(s, team, released, problem[0]))
        changes = packed_tree.restore(problem, start, args.ms, event)
        for i, p in changes:
            s.move(i, p)
            if start[i] == p:
                changed.remove(i)
        event.update(
            t=args.seconds + (now() - end), changes=changes, polish_s=now() - begin
        )
        events.append(event)


def trial(
    case: dict,
    start: list,
    bands: list,
    setup: float,
    arm: str,
    args: argparse.Namespace,
) -> list:
    """Charge selection, indexing, model builds, solves and integration."""
    begin = now()
    if arm == "whole":
        changes, status, gain, ub = whole(
            case, start, bands, args.root, begin + args.seconds - setup
        )
        return [
            {
                "t": now() - begin + setup,
                "status": status,
                "gain": gain,
                "ub": ub,
                "changes": changes,
            }
        ]
    s = workload.Schedule(case, start, bands)
    before = now()
    scores = trades.available_points(s) if arm in INDEXED else None
    screen = quick.Index if arm in QUICK else screening.Index
    index = screen(s, scores) if arm in COMPACT else None
    scarcity = (
        trades.Scarcity(s, scores, policy=arm.split("-")[1])
        if arm in ANCHORED
        else None
    )
    remaining = None
    if arm in PRICED:
        prices = pricing.Prices(s, pricing.estimate(s))
        selector = quick.Selector if arm in QUICK else pricing.Selector
        scarcity = selector(s, scores, prices)
        remaining = prices.upper - sum(s.points[i][p] for i, p in enumerate(start))
        require(remaining >= 0, "start above global upper bound")
    index_s = now() - before
    generator = quick.Draws if arm in QUICK else Random
    rng = generator(args.sample_seed)
    events = []
    end = begin + args.seconds - setup
    use_batch = (
        args.batch and arm not in PACKED and (arm.startswith("loki") or arm == "random")
    )
    with (
        trades.batch(
            args.root,
            args.ms,
            direct=arm.endswith("-direct"),
            guided=arm in (GUIDED, PROJECTED),
            tree=arm in TREE_ARMS,
        )
        if use_batch
        else nullcontext() as worker
    ):
        primary_end = (
            end - min(POLISH_SECONDS, max(0, (end - now()) / 2))
            if arm == POLISH
            else end
        )
        while now() < primary_end:
            event = {"index_s": index_s} if scores is not None and not events else {}
            if remaining is not None and not events:
                event.update(prices=prices.prices, upper=prices.upper)
            changes, status, ub = step(
                s,
                arm,
                rng,
                args.root,
                args.size,
                args.count,
                args.ms,
                worker,
                event,
                scores,
                index,
                scarcity,
            )
            if arm == "neutral":
                gain = sum(s.points[i][p] - s.points[i][start[i]] for i, p in changes)
                start = s.roster.copy()
            else:
                gain = sum(
                    s.points[i][p] - s.points[i][s.roster[i]] for i, p in changes
                )
                if gain > 0:
                    for i, p in changes:
                        s.move(i, p)
            events.append(
                {
                    **event,
                    "t": now() - begin + setup,
                    "status": status,
                    "gain": gain,
                    "ub": ub,
                    "changes": changes,
                }
            )
            if remaining is not None:
                remaining -= max(0, gain)
                require(remaining >= 0, "proposal above global upper bound")
                if not remaining:
                    break
    _polish(s, start, args, events, end, arm)
    return events


def check_bounds(arm: str, e: dict) -> None:
    """Keep skip certificates separate from local solver proofs."""
    if e["status"] == "polish":
        require(
            arm == POLISH and e["gain"] == 0 and e["ub"] is None, "invalid restoration"
        )
        return
    if arm in SCREENED:
        require(e["screen_ub"] >= max(0, e["gain"]), "invalid screen bound")
        require((e["status"] == "screened") == (e["screen_ub"] == 0), "unsafe skip")
    if e["status"] == "screened":
        require(arm in SCREENED and not e["changes"] and e["ub"] == 0, "invalid skip")
    if e["status"] == "recovered":
        require(
            arm in RECOVER
            and e["changes"]
            and e.get("source")
            and e["gain"] == e["ub"] == e["screen_ub"] > 0,
            "invalid recovered optimum",
        )
    if e["status"] == "optimal":
        require(e["gain"] == e["ub"], "invalid local optimum")
    if e["status"] == "feasible":
        require(e["gain"] <= e["ub"], "invalid local bound")


def _check_tie(
    case: dict, bands: list, arm: str, roster: list, start: list, points: int, e: dict
) -> None:
    if "tie_status" not in e:
        require(e["status"] != "polish", "missing restoration proof status")
        return
    changed = e["changes"]
    if e["status"] == "polish":
        restored = sum(start[i] == p for i, p in changed)
        require(
            all(roster[i] != start[i] for i, _ in changed)
            and restored == e["tie_after"]
            and (not changed or restored > 0),
            "restoration drift",
        )
    if "primary" in e:
        first = roster.copy()
        for i, p in e["primary"]:
            first[i] = p
        original = workload.measure(case, first, bands)
        require(
            arm == STABLE
            and e["status"] == "optimal"
            and e["gain"] > 0
            and original["penalty"] == 0
            and original["points"] == points + e["gain"]
            and len(changed) <= len(e["primary"]),
            "primary score drift",
        )
    require(
        e["tie_status"] in ("optimal", "timeout", "fixed")
        and (e["tie_status"] == "optimal" or changed == e.get("primary", [])),
        "unproved tie change",
    )


def verify(case: dict, start: list, arm: str, events: list, seconds: float) -> dict:
    """Independently replay even rejected and late proposals before crediting gains."""
    bands = workload.targets(case)
    score = workload.measure(case, start, bands)
    require(score["penalty"] == 0, "unproven fairness")
    points = score["points"]
    roster = start.copy()
    upper = None
    if arm in PRICED and events:
        upper = pricing.check(case, bands, events[0]["prices"])
        require(upper == events[0]["upper"] and points <= upper, "global bound drift")
    stats = Counter()
    previous = 0.0
    for e in events:
        require(previous <= e["t"] and previous <= seconds, "invalid event clock")
        previous = e["t"]
        check_bounds(arm, e)
        changed = e["changes"]
        _check_tie(case, bands, arm, roster, start, points, e)
        proposal = roster.copy()
        for i, p in changed:
            proposal[i] = p
        if changed:
            check = workload.measure(case, proposal, bands)
            require(
                check["penalty"] == 0 and check["points"] == points + e["gain"], "drift"
            )
        else:
            require(e["gain"] == 0, "phantom gain")
        if upper is not None:
            require(points + e["gain"] <= upper, "invalid global bound")
        if e["t"] > seconds:
            continue
        stats[e["status"]] += 1
        if e["gain"] > 0 or arm == "neutral" or e["status"] == "polish":
            roster = proposal
            points += e["gain"]
        if e["gain"] > 0:
            stats["wins"] += 1
            stats["multi"] += len(changed) > 2
    return {
        "final": points,
        **({"upper": upper} if upper is not None else {}),
        "stats": dict(stats),
        "overrun": max(0, events[-1]["t"] - seconds) if events else 0,
    }


def run(args: argparse.Namespace) -> None:
    """Rotate serial order and charge the same measured construction to every arm."""
    from ortools.sat.python import cp_model  # noqa: F401 - warm all arms before timing

    args.root.mkdir(parents=True)
    for index, seed in enumerate(args.seeds):
        begin = now()
        case = ed.generate(seed)
        stages = construct(case, "fair", begin)
        start = stages[-1]["roster"]
        bands = workload.targets(case)
        score = workload.measure(case, start, bands)
        setup = now() - begin
        require(
            score["penalty"] == 0 and setup < args.seconds,
            "start must be fair and within deadline",
        )
        data = {
            "seed": seed,
            "sample_seed": args.sample_seed,
            "start": score["points"],
            "setup": setup,
            "seconds": args.seconds,
            "size": args.size,
            "count": args.count,
            "ms": args.ms,
            "batch": args.batch,
        }
        (args.root / f"{seed}.json").write_text(json.dumps(dict(data, stages=stages)))
        offset = index % len(args.arms)
        for arm in args.arms[offset:] + args.arms[:offset]:
            before = now()
            events = trial(case, start, bands, setup, arm, args)
            elapsed = now() - before + setup
            (args.root / f"{seed}-{arm}.json").write_text(json.dumps(events))
            result = verify(case, start, arm, events, args.seconds)
            row = dict(data, arm=arm, elapsed=elapsed, **result)
            with (args.root / "results.jsonl").open("a") as out:
                print(json.dumps(row), file=out)
            print(seed, arm, score["points"], result, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("seeds", type=int, nargs="+")
    parser.add_argument(
        "--arms",
        choices=ARMS + DIRECT + SCREENED + ("whole",),
        nargs="+",
        default=list(ARMS),
    )
    parser.add_argument("--sample-seed", type=int, default=1)
    parser.add_argument("--seconds", type=float, default=6)
    parser.add_argument("--size", type=int, default=4)
    parser.add_argument("--count", type=int, default=8)
    parser.add_argument("--ms", type=int, default=12)
    parser.add_argument("--batch", action="store_true")
    args = parser.parse_args()
    if len(set(args.seeds)) != len(args.seeds) or len(set(args.arms)) != len(args.arms):
        parser.error("duplicate arm or seed")
    if not 2 <= args.size <= 70 or not 1 <= args.count <= 40 or args.ms < 1:
        parser.error("use 2-70 physicians, 1-40 shifts and a positive search cap")
    if set(args.arms) & set(SCREENED) and (
        args.size > 4 or args.size * args.count > 32
    ):
        parser.error("screening supports up to 4 physicians and 32 shifts")
    if set(args.arms) & set(INDEXED) and args.size != 4:
        parser.error("ranked and partial selection require four physicians")
    run(args)
