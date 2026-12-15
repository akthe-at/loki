"""Three-site, 26-week championship fixtures. All personnel data are synthetic."""

import json
from collections import Counter
from collections.abc import Iterator
from itertools import pairwise
from pathlib import Path
from random import Random

from checks import require

# Hours from the start of the shift date. Day zero is Monday.
DAILY = {
    "Site A": [(7, 19)],
    "Site B": [(7, 16), (8, 17), (11, 20), (15, 24), (23, 32)],
    "Site C": [
        (7, 16),
        (9, 18),
        (10, 16),
        (14, 23),
        (15, 24),
        (16, 22),
        (17, 26),
        (23, 32),
    ],
}
WEEKS = 26
WEEK_SLOTS = 7 * sum(map(len, DAILY.values()))
PREFIX = 24 * WEEK_SLOTS
SEEDS = (1001, 1002, 1003)
HOLDOUT = (8101, 8102, 8103)


def generate(seed: int) -> dict:
    """Generate leave independently of coverage, then construct a greedy reference."""
    rng = Random(seed)  # noqa: S311 - reproducible synthetic leave
    sites = [["Site A"]] * 2 + [["Site B"]] * 7 + [["Site C"]] * 11 + [list(DAILY)] * 50
    days = WEEKS * 7
    away = []
    for _ in sites:
        first = rng.randrange(days - 6)
        leave = set(range(first, first + 7))
        leave.update(d for d in range(days) if rng.random() < 0.2)
        away.append(sorted(leave))
    case = {
        "championship": 6,
        "seed": seed,
        "sites": sites,
        "away": away,
        "slots": sorted(
            [day * 24 + a, day * 24 + b, site]
            for day in range(days)
            for site, shifts in DAILY.items()
            for a, b in shifts
        ),
        "rest": 12,
        "capacity": 40,
        "weekly": 3,
        "weekend": 12,
        "nights": 14,
        "hours": [288, 351],
    }
    case["greedy"] = _greedy(case, rng)
    case["preferred"] = [[rng.choice(s), rng.randrange(3)] for s in sites]
    return case


def _available(case: dict, slot: list, p: int) -> bool:
    start, end, site = slot
    away = case["away"][p]
    return (
        site in case["sites"][p]
        and start // 24 not in away
        and (end - 1) // 24 not in away
    )


def _greedy(case: dict, rng: Random) -> list[int]:
    """Forward only. Later decisions never affect the suggested prefix."""
    people = range(len(case["sites"]))
    free = [0] * len(people)
    hours, count, weekends, nights, weeks = (Counter() for _ in range(5))
    roster = []
    for slot in case["slots"]:
        a, b, _ = slot
        week = a // 168
        weekend = a // 24 % 7 >= 5
        night = b > (a // 24 + 1) * 24
        choices = (
            (hours[p], weekends[p] * weekend + nights[p] * night, rng.random(), p)
            for p in people
            if _available(case, slot, p)
            and free[p] <= a
            and weeks[p, week] < case["weekly"]
            and count[p] < case["capacity"]
            and weekends[p] + weekend <= case["weekend"]
            and nights[p] + night <= case["nights"]
            and hours[p] + b - a <= case["hours"][1]
        )
        p = min(choices)[-1]
        roster.append(p)
        hours[p] += b - a
        count[p] += 1
        free[p] = b + case["rest"]
        weeks[p, week] += 1
        weekends[p] += weekend
        nights[p] += night
    return roster


def verify(case: dict, roster: list[int], score: int | None) -> dict:
    """Check the original intervals and calendars without OPB rows or variable IDs."""
    require(len(roster) == len(case["slots"]), "incomplete schedule")
    work = [[] for _ in case["sites"]]
    points = 0
    for (a, b, site), p in zip(case["slots"], roster, strict=True):
        require(type(p) is int and 0 <= p < len(work), "invalid physician")
        require(site in case["sites"][p], "site eligibility")
        require(all(h // 24 not in case["away"][p] for h in range(a, b)), "leave")
        work[p].append((a, b))
        preferred_site, band = case["preferred"][p]
        points += (site == preferred_site) + 2 * (a % 24 // 8 == band)
    report = []
    for intervals in work:
        intervals.sort()
        require(
            all(c - b >= case["rest"] for (_, b), (c, _) in pairwise(intervals)), "rest"
        )
        weeks = Counter(a // 168 for a, _ in intervals)
        require(max(weeks.values(), default=0) <= case["weekly"], "weekly")
        require(len(intervals) <= case["capacity"], "capacity")
        nights = sum((b - 1) // 24 != a // 24 for a, b in intervals)
        weekend = sum(a // 24 % 7 in (5, 6) for a, _ in intervals)
        require(
            nights <= case["nights"] and weekend <= case["weekend"], "night/weekend"
        )
        hours = sum(b - a for a, b in intervals)
        if case["hours"]:
            lo, hi = case["hours"]
            require(lo <= hours <= hi, "hours")
        report.append(
            {
                "shifts": len(intervals),
                "hours": hours,
                "nights": nights,
                "weekends": weekend,
            }
        )
    require(score == (points if case["optimize"] else None), "preference score")
    return {"loads": report, "points": points}


def cliques(work: list, rest: int) -> Iterator[list[int]]:
    """Emit maximal cliques of half-open shifts extended by the rest period."""
    active = []
    for j, (a, b, x) in enumerate(work):
        active = [(end, y) for end, y in active if end > a]
        active.append((b + rest, x))
        if len(active) > 1 and (
            j + 1 == len(work) or work[j + 1][0] >= min(end for end, _ in active)
        ):
            yield [y for _, y in active]


def _limits(case: dict, work: list) -> list[str]:
    def cap(ids: list, limit: int) -> str:
        return " ".join(f"-1 x{x}" for x in ids) + f" >= {-limit} ;"

    rows = [cap(ids, 1) for ids in cliques(work, case["rest"])]
    rows.append(cap([x for _, _, x in work], case["capacity"]))
    if case["hours"]:
        lo, hi = case["hours"]
        for sign, rhs in [(1, lo), (-1, -hi)]:
            terms = " ".join(f"{sign * (b - a)} x{x}" for a, b, x in work)
            rows.append(f"{terms} >= {rhs} ;")
    rows.append(cap([x for a, b, x in work if b > 24 * (a // 24 + 1)], case["nights"]))
    rows.append(cap([x for a, _, x in work if a // 24 % 7 >= 5], case["weekend"]))
    weeks = [[] for _ in range(WEEKS)]
    for a, _, x in work:
        weeks[a // 168].append(x)
    rows.extend(cap(ids, case["weekly"]) for ids in weeks if ids)
    return rows


def _index(case: dict, prefix: list) -> dict:
    ids = dict.fromkeys(prefix)
    for i, slot in enumerate(case["slots"]):
        for p in range(len(case["sites"])):
            if _available(case, slot, p):
                ids[i, p] = None
    return {key: j for j, key in enumerate(ids, 1)}


def _promoted(name: str, kind: str) -> bool:
    return name.endswith("-twin") or (
        kind == "ed-points" and not name.endswith("-ordinary")
    )


def _suggestions(name: str, case: dict, index: dict) -> list[int]:
    limit = PREFIX
    if name.endswith("-4w"):
        limit = 4 * WEEK_SLOTS
    elif name.endswith("-12w"):
        limit = 12 * WEEK_SLOTS
    hints = []
    for i, p in enumerate(case["greedy"][:limit]):
        if name.endswith("-noisy") and i % 10 == 9:
            # Change one in ten picks to the next available person, wrapping
            # at the end. Do not repair rest or load violations.
            n = len(case["sites"])
            others = ((p + j) % n for j in range(1, n))
            p = next(q for q in others if (i, q) in index)
        hints.append(index[i, p])
    return hints


def write(root: Path, name: str, data: dict, kind: str) -> None:
    """Compile the same sparse assignment model for both adapters."""
    case = dict(data, optimize=kind == "ed-points")
    if kind == "ed-cover":
        case["hours"] = None
    verify(dict(case, optimize=False), case["greedy"], None)
    prefix = list(enumerate(case["greedy"][:PREFIX]))
    index = _index(case, prefix if _promoted(name, kind) else [])
    if name.endswith("-shuffled"):
        keys = list(index)
        Random(case["seed"]).shuffle(keys)  # noqa: S311 - reproducible permutation
        index = {key: j for j, key in enumerate(keys, 1)}
    people = [[] for _ in case["sites"]]
    rows, points = [], []
    for i, (a, b, site) in enumerate(case["slots"]):
        group = []
        for p, work in enumerate(people):
            if (x := index.get((i, p))) is None:
                continue
            group.append(x)
            work.append((a, b, x))
            target, band = case["preferred"][p]
            w = (target == site) + 2 * (band * 8 <= a % 24 < band * 8 + 8)
            if case["optimize"] and w:
                points.append(f"-{w} x{x}")
        rows.append(" ".join(f"+1 x{x}" for x in group) + " >= 1 ;")
        rows.append(" ".join(f"-1 x{x}" for x in group) + " >= -1 ;")
    for work in people:
        rows.extend(_limits(case, work))
    header = f"* #variable= {len(index)} #constraint= {len(rows)}"
    if points:
        rows.insert(0, "min: " + " ".join(points) + " ;")
    (root / f"{name}.opb").write_text("\n".join([header, *rows, ""]))
    (root / f"{name}.json").write_text(
        json.dumps({"case": case, "assignments": list(index)})
    )
    hints = _suggestions(name, case, index)
    (root / f"{name}.hints").write_text(" ".join(map(str, hints)))


def validate(
    data: dict,
    stats: dict,
    witness: dict | None,
    score: int | None,
    upper: int | None,
    *,
    hints: list[int] | None = None,
) -> None:
    """Independently score the reference and any solver witness."""
    case = data["case"]
    ref = verify(dict(case, optimize=False), case["greedy"], None)
    require(
        stats["status"] != "infeasible", "greedy schedule contradicts infeasibility"
    )
    if case["optimize"]:
        stats["greedy_score"] = ref["points"]
        if upper is not None:
            require(upper >= ref["points"], "greedy schedule contradicts bound")
    elif witness:
        stats["first_reported_ms"] = stats["solve_ms"]
    if witness is None:
        return
    roster = [None] * len(case["slots"])
    for x in witness["true_ids"]:
        i, p = data["assignments"][x - 1]
        require(roster[i] is None, "double booking")
        roster[i] = p
    report = verify(case, roster, score)
    witness.update(roster=roster, report=report)
    hours = [r["hours"] for r in report["loads"]]
    stats["hour_range"] = [min(hours), max(hours)]
    if hints is not None:
        stats["retained"] = len(set(hints).intersection(witness["true_ids"]))


def annotate(row: dict, events: list[dict]) -> None:
    """Feasibility ends at the checked solution. Optimization can continue."""
    if row.get("split") in ("ed-priority", "ed-holdout"):
        row["report_family"] = row["name"].replace(f"-{row['data_seed']}", "")
    if row.get("family") in ("ed-cover", "ed-hours") and row["witness_id"]:
        row["first_checked_ms"] = row["solve_ms"]
        row["first_work"] = row["work"]
    if "greedy_score" in row:
        row["beat_greedy_ms"] = next(
            (e["ms"] for e in events if -e["cost"] > row["greedy_score"]), None
        )


def population(split: str = "ed") -> dict:
    """Leave the published v6 inputs and their lock unchanged."""
    seeds = HOLDOUT if split == "ed-holdout" else SEEDS
    models = [("ed-hours", ""), ("ed-hours", "-twin"), ("ed-points", "")]
    if split == "ed":
        models.insert(0, ("ed-cover", ""))
    else:
        models.append(("ed-points", "-ordinary"))
        if split == "ed-priority":
            models.extend(
                ("ed-hours", suffix)
                for suffix in ("-4w", "-12w", "-noisy", "-shuffled")
            )
    return {
        f"{kind}-{seed}{suffix}": (split, kind, seed)
        for seed in seeds
        for kind, suffix in models
    }


def _priority_blocks(suite: str, name: str, kind: str) -> list:
    promoted = _promoted(name, kind)
    if suite == "champ-ed-compare":
        if kind != "ed-points" or promoted:
            return []
        return [
            (10000, 0, 1, "hints", ["priority", "matched", "native"]),
            (10000, 0, 1, "first", ["priority-direct", "native-direct"]),
            (10000, 0, 1, "hints", ["priority-direct", "native-direct"]),
        ]
    arms = ["default"] if promoted else ["default", "priority"]
    mode = "warm" if promoted else "hints"
    if kind == "ed-hours":
        if suite == "champ-ed-holdout":
            return [(1000, 0, 1, mode, arms)]
        return [(0, 0.4, 1, mode, arms)]
    # The same deterministic cap with and without stopping at the first
    # incumbent lets the checker verify that incumbent independently.
    if not promoted and suite == "champ-ed-holdout":
        arms = ["priority"]
    return [(0, 6, 1, m, arms) for m in ("first", mode)]


def blocks(suite: str, name: str, kind: str, seed: int) -> list:
    """Separate chronological versus promoted IDs and with versus without hints."""
    if suite in ("champ-ed-priority", "champ-ed-holdout", "champ-ed-compare"):
        return _priority_blocks(suite, name, kind)
    promoted = _promoted(name, kind)
    mode = "warm" if promoted else "cold"
    arms = ["default", "matched", "native"]
    if suite == "champ-ed-direct":
        if kind != "ed-points":
            return []
        return [(10000, 0, 1, mode, ["no-lp", "native-direct"])]
    if suite == "champ-ed-starts":
        if kind != "ed-hours":
            return []
        modes = ("ordered", "warm") if promoted else ("cold", "hints")
        return [
            (10000, 0, 1, m, ["default", "priority"] if m == "hints" else ["default"])
            for m in modes
        ]
    if suite == "champ-ed-smoke":
        return [(1000, 0, 1, mode, arms)] if seed == SEEDS[0] and promoted else []
    if kind == "ed-points":
        arms.insert(1, "branch/adaptive")
    return [(10000, 0, 1, mode, arms)]
