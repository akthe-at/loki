"""Frozen synthetic championship populations and independent application metrics."""

import hashlib
import json
from itertools import product
from pathlib import Path
from random import Random

import cases
import ed
import neighborhoods
from checks import require

VERSION = 1
SEEDS = {"dev": (307,), "tune": (401, 409), "final": (503, 509, 521, 523)}
FAMILIES = (
    "balanced",
    "permuted",
    "review",
    "weighted",
    "week",
    "tight",
    "shortage",
    "spread",
    "targets",
    "mixed28",
    "mixed31",
    "capacity",
)
CONTROL = ("tiny", "locks", "qualification", "rest", "overload", "easy480", "short480")
IMPOSSIBLE = {"locks", "qualification", "rest", "overload"}
ED_LOCKS = {
    split: Path(__file__).with_name(f"{split}.sha256")
    for split in ("ed", "ed-priority", "ed-holdout", "ed-exchange", "ed-balanced")
}
PREFERENCE_LOCK = Path(__file__).with_name("preference.sha256")
MONTHLY_LOCK = Path(__file__).with_name("monthly.sha256")
BOUNDS_LOCK = Path(__file__).with_name("bounds.sha256")
BLIND_LOCK = Path(__file__).with_name("productivity.sha256")
LOCK = Path(__file__).with_name("championship.sha256")


def _control(kind: str) -> dict:
    if kind.endswith("480"):
        return cases.coverage_case(kind)
    if kind == "tiny":
        data = cases.fairness_case("choice")
        data.pop("targets")
        data.update(
            fair="targets",
            contracts={"A": 1, "B": 2, "C": 0},
            points={s: dict.fromkeys("ABC", 0) for s in data["slots"]},
        )
        data["points"]["2.0.D"]["A"] = -2
        return data
    # Four simultaneous/day-or-night duties need four distinct people.
    data = cases.generate(kind, 0, 3, 6, 2)
    data.update(full=True, objectives=[])
    if kind == "locks":
        data["locks"] = {"0.0.D": "B", "0.1.D": "B"}
    elif kind == "rest":
        data["locks"] = {"0.0.N": "B", "1.0.D": "B"}
    elif kind == "qualification":
        data["eligible"]["N"] = ["B"]
    else:
        data["capacity"] = dict.fromkeys(data["staff"], 2)
        data["capacity"]["A"] = 1
    return data


def _mixed(data: dict, rng: Random) -> None:
    staff = data["staff"]
    people = rng.sample(staff, len(staff))
    data["categories"] = dict(
        zip(people, ["attending"] * 6 + ["resident"] * 5 + ["flight"] * 3, strict=True)
    )
    data["eligible"] = {
        "D": people[:11],
        "N": people[:9],
        "specialist": people[:4],
        "medflight": [*people[11:], people[4]],
    }
    data.update(fair="targets", night_limit=2)
    for d in range(data["days"]):
        for site, role, hour in [(0, "specialist", 0), (1, "medflight", 12)]:
            t = 24 * d + hour
            data["slots"][f"{d}.{site}.{role}"] = {
                "start": t,
                "end": t + 12,
                "role": role,
                "site": site,
                "need": 1,
            }
    data["locks"] = {"0.0.specialist": people[0], "4.1.medflight": people[-1]}


def generate(kind: str, seed: int) -> dict:
    """Generate unrelated draws without planting or passing a solution."""
    if kind in CONTROL:
        return _control(kind)
    if kind in ("balanced", "permuted", "review", "weighted", "capacity"):
        data = neighborhoods.balanced(seed, review=kind == "review")
        if kind == "permuted":
            data["permutation"] = seed
        if kind == "capacity":
            data.pop("preferred")
            data["objectives"] = []
        if kind != "weighted":
            return data
        data.pop("preferred")
        data.update(weighted=True, objectives=["maximize signed points"])
    else:
        days, people = {
            "week": (7, 10),
            "tight": (14, 7),
            "shortage": (28, 9),
            "spread": (7, 7),
            "targets": (14, 9),
            "mixed28": (28, 14),
            "mixed31": (31, 14),
        }[kind]
        data = cases.generate(kind, seed, days, people, 2)
        data["days"] = days
    rng = Random(seed)  # noqa: S311 - synthetic inputs
    if kind.startswith("mixed"):
        _mixed(data, rng)
    if kind in ("spread", "targets"):
        data.update(fair=kind, full=True)
    _preferences(data, kind, rng)
    if "categories" in data:
        data["night"] = {
            p: (
                0
                if p not in data["eligible"]["N"] + data["eligible"]["medflight"]
                else 7
            )
            for p in data["staff"]
        }
        data["weekend"] = dict.fromkeys(data["staff"], 4)
    return data


def _preferences(data: dict, kind: str, rng: Random) -> None:
    staff, slots = data["staff"], data["slots"]
    if kind != "weighted":
        _workloads(data, rng)
    if "fair" in data or kind == "weighted":
        data["points"] = {
            s: {p: rng.choice([-7, -3, -1, 0, 0, 1, 2, 5, 9]) for p in staff}
            for s in slots
        }
    if "fair" in data:
        data["objectives"] = ["coverage", data["fair"], "signed points"]


def _workloads(data: dict, rng: Random) -> None:
    staff, slots, days = data["staff"], data["slots"], data["days"]
    mean = len(slots) // len(staff)
    data["capacity"] = {p: mean + rng.randint(2, 4) for p in staff}
    if data["kind"] == "tight":
        data["capacity"] = dict.fromkeys(staff, mean)
    if data["kind"] == "shortage":
        data["eligible"]["N"] = rng.sample(staff, 3)
    if "fair" in data:
        data["minimum"] = dict.fromkeys(staff, max(1, mean - 4))
        data["contracts"] = {p: mean + rng.randint(-2, 2) for p in staff}
    data["unavailable"] = {}
    for p in staff:
        leave = rng.randrange(days - 1)
        data["unavailable"][p] = [
            s
            for s, v in slots.items()
            if (v["start"] // 24 in (leave, leave + 1) or rng.random() < 0.1)
            and data["locks"].get(s) != p
        ]


def measures(data: dict, roster: dict) -> dict:
    """Recount from exported IDs independently of auxiliary integer channels."""
    loads = {p: list(roster.values()).count(p) for p in data["staff"]}
    report = {"loads": loads, "vacancies": [s for s, p in roster.items() if p is None]}
    if "fair" not in data:
        return report
    nights = dict.fromkeys(loads, 0)
    weekends = dict.fromkeys(loads, 0)
    points = 0
    for s, p in roster.items():
        if p is not None:
            start = data["slots"][s]["start"]
            nights[p] += int(start % 24 == 12)
            weekends[p] += int(start // 24 % 7 >= 5)
            points += data["points"][s][p]
    deviations = [abs(loads[p] - t) for p, t in data["contracts"].items()]
    if "categories" in data:
        for counts, key in [(nights, "night"), (weekends, "weekend")]:
            deviations.extend(abs(counts[p] - t) for p, t in data[key].items())
    spread = max(loads.values()) - min(loads.values())
    fair = spread if data["fair"] == "spread" else max(deviations)
    return report | {
        "nights": nights,
        "weekends": weekends,
        "points": points,
        "spread": spread,
        "worst": max(deviations),
        "vector": [-sum(loads.values()), fair, -points],
    }


def enumerate_tiny(data: dict) -> list[list[int]]:
    """Return all attainable vectors including suboptimal assignments."""
    result = []
    for values in product([None, *data["staff"]], repeat=len(data["slots"])):
        roster = dict(zip(data["slots"], values, strict=True))
        try:
            cases.check(data, roster, sum(p is not None for p in values))
        except ValueError:
            continue
        result.append(measures(data, roster)["vector"])
    return result


def _aux(data: dict, ids: list) -> str:
    rows = [" ".join(str(-data["points"][s][p]) for s, p in ids)]
    for key in ("contracts", "night", "weekend"):
        for person, t in data.get(key, {}).items():
            terms = []
            for i, (s, p) in enumerate(ids, 1):
                start = data["slots"][s]["start"]
                if p == person and (
                    key == "contracts"
                    or (key == "night" and start % 24)
                    or (key == "weekend" and start // 24 % 7 >= 5)
                ):
                    terms.append(i)
            rows.append(" ".join(map(str, [t, *terms])))
    return "\n".join(rows) + "\n"


def population() -> dict:
    """Assign distinct data seeds except for deliberate ordering twins."""
    entries = {k: ("control", k, 0) for k in CONTROL}
    for seed in (211, 223):
        entries[f"legacy-{seed}"] = ("control", "balanced", seed)
    for split, seeds in SEEDS.items():
        for base in seeds:
            for i, kind in enumerate(FAMILIES):
                seed = base * 100 + (0 if kind == "permuted" else i)
                entries[f"{kind}-{base}"] = (split, kind, seed)
    return entries


def blind_population() -> dict:
    """Productivity v2, separate from every v1 schedule."""
    return _holdout((607, 613, 619), "blind")


def bounds_population() -> dict:
    """Objective bounds v3, with extra draws of the weighted objective."""
    entries = _holdout((701, 709, 719), "bounds")
    for base in (727, 733, 739, 743):
        entries[f"weighted-{base}"] = (
            "bounds",
            "weighted",
            base * 100 + FAMILIES.index("weighted"),
        )
    return entries


def monthly_population() -> dict:
    """Version 4 adds independent monthly draws and both ordering twins."""
    return _months((811, 821, 829, 839, 853, 857), "monthly")


def preference_population() -> dict:
    """Version 5 reserves fresh ranked months and controls for final bounds."""
    return _months((907, 911, 919, 929, 937, 941), "preference")


def _months(bases: tuple[int, ...], split: str) -> dict:
    entries = _holdout(bases[:3], split)
    for base in bases[3:]:
        for kind in ("mixed28", "mixed31"):
            entries[f"{kind}-{base}"] = (
                split,
                kind,
                base * 100 + FAMILIES.index(kind),
            )
    for kind in ("mixed28", "mixed31"):
        for base in (bases[0], bases[3]):
            name = f"{kind}-{base}"
            entries[f"{name}-twin"] = entries[name]
    return entries


def _holdout(bases: tuple[int, ...], split: str) -> dict:
    entries = {}
    for base in bases:
        kinds = ["weighted", "targets", "mixed28", "mixed31"]
        if base != bases[-1]:
            kinds.extend(["balanced", "permuted", "review"])
        for kind in kinds:
            seed = base * 100 + (0 if kind == "permuted" else FAMILIES.index(kind))
            name = f"{kind}-{base}"
            entries[name] = (split, kind, seed)
            if base == bases[0] and kind in ("weighted", "mixed31"):
                entries[f"{name}-twin"] = entries[name]
    return entries


def freeze(root: Path, *, blind: bool = False) -> str:
    """Hash all inputs, including source semantics, in fixed file order."""
    return (
        _freeze(root, blind_population(), 2)
        if blind
        else _freeze(root, population(), VERSION)
    )


def freeze_bounds(root: Path) -> str:
    """Generate v3 inputs without scheduling a solver run."""
    return _freeze(root, bounds_population(), 3)


def _freeze(root: Path, entries: dict, version: int) -> str:
    lines = []
    for name, (_, kind, seed) in entries.items():
        data = generate(kind, seed)
        data["championship"] = version
        if name.endswith("-twin"):
            data["permutation"] = seed
        cases.make_input(root, name, data)
        if "fair" in data:
            ids = json.loads((root / f"{name}.json").read_text())["assignments"]
            (root / f"{name}.lex").write_text(_aux(data, ids))
        if kind == "balanced":
            (root / f"{name}.days").write_text(neighborhoods.groups(data, "days"))
        lines.append(f"{_digest(root, name)}  {name}")
    return "\n".join(lines) + "\n"


def freeze_ed(root: Path, split: str = "ed") -> str:
    """Freeze the original calendars, variable IDs, OPB and partial suggestions."""
    entries = ed.population(split)
    draws = {seed: ed.generate(seed) for seed in {v[2] for v in entries.values()}}
    lines = []
    for name, (_, kind, seed) in entries.items():
        ed.write(root, name, draws[seed], kind)
        lines.append(f"{_digest(root, name)}  {name}")
    return "\n".join(lines) + "\n"


def _digest(root: Path, name: str) -> str:
    paths = sorted(root.glob(f"{name}.*"))
    return hashlib.sha256("".join(cases.digest(p) for p in paths).encode()).hexdigest()


def version(split: str) -> int:
    """Identify the locked population for a championship job."""
    if split in ED_LOCKS:
        return 6
    return {"blind": 2, "bounds": 3, "monthly": 4, "preference": 5}.get(split, VERSION)


def verify_lock(root: Path, *, split: str = "control") -> None:
    """Verify source, ordering, sidecar and grouping identities on replay."""
    lock = (
        ED_LOCKS[split]
        if split in ED_LOCKS
        else {
            1: LOCK,
            2: BLIND_LOCK,
            3: BOUNDS_LOCK,
            4: MONTHLY_LOCK,
            5: PREFERENCE_LOCK,
        }[version(split)]
    )
    for line in lock.read_text().splitlines():
        expected, name = line.split()
        require(_digest(root, name) == expected, f"changed championship input {name}")


def validate(
    job: dict, stats: dict, events: list, witness: dict | None, case: dict
) -> None:
    """Check the original rules, vector, proof scope and analytic controls."""
    name = job["name"]
    status = stats["status"]
    if name in IMPOSSIBLE:
        require(status in ("infeasible", "unknown"), name)
    if name == "tiny" and status != "unknown":
        require(witness is not None, "tiny must have a solution")
    if name.endswith("480"):
        require(status != "infeasible", name)
    if witness is None:
        require(not stats.get("proven_goals"), "proof without witness")
        return
    report = measures(case, witness["roster"])
    witness["report"] = report
    if case["kind"] == "shortage":
        day = sum(s["role"] == "D" for s in case["slots"].values())
        cap = sum(case["capacity"][p] for p in case["eligible"]["N"])
        require(sum(report["loads"].values()) <= day + cap, "night capacity ceiling")
    if "vector" in report:
        _ranked_check(job, stats, events, case, report)


def _ranked_check(
    job: dict, stats: dict, events: list, case: dict, report: dict
) -> None:
    name, status = job["name"], stats["status"]
    vector = report["vector"]
    prefix = stats["proven_goals"]
    require(0 <= prefix <= 3 and (prefix == 3) == (status == "optimal"), status)
    require(vector == events[-1]["vector"], (vector, events[-1]))
    stats.update(vector=vector, active_goal=prefix if prefix < 3 else None)
    possible = enumerate_tiny(case) if name == "tiny" else []
    previous = None
    for e in events:
        k = e["prefix"]
        require(0 <= k <= prefix and e["vector"][0] == e["cost"], e)
        if previous:
            require(previous["vector"] > e["vector"] and previous["prefix"] <= k, e)
        if possible:
            require(e["vector"] in possible and e["vector"][:k] == min(possible)[:k], e)
        previous = e
    if possible:
        require(vector[:prefix] == min(possible)[:prefix], vector)
        require(job["mode"] == "first" or prefix == 3, "tiny not proved")


def _population(root: Path, suite: str) -> dict:
    if suite.startswith("champ-ed"):
        split = {
            "champ-ed-priority": "ed-priority",
            "champ-ed-compare": "ed-priority",
            "champ-ed-balanced": "ed-balanced",
            "champ-ed-exchange-standard": "ed-exchange",
            "champ-ed-exchange": "ed-exchange",
            "champ-ed-holdout": "ed-holdout",
        }.get(suite, "ed")
        require(
            freeze_ed(root, split) == ED_LOCKS[split].read_text(),
            "ED population changed",
        )
        return ed.population(split)
    blind = suite in (
        "champ-productivity-blind",
        "champ-bounds-cross",
        "champ-month-cross",
        "champ-bounds-repeat",
    )
    if suite in ("champ-pref-blind", "champ-pref-work"):
        entries = preference_population()
        require(
            _freeze(root, entries, 5) == PREFERENCE_LOCK.read_text(),
            "population changed",
        )
    elif suite in (
        "champ-month-blind",
        "champ-month-work",
        "champ-pref-screen",
        "champ-pref-repeat",
    ):
        entries = monthly_population()
        require(
            _freeze(root, entries, 4) == MONTHLY_LOCK.read_text(), "population changed"
        )
    elif suite in (
        "champ-bounds-blind",
        "champ-bounds-work",
        "champ-month-screen",
        "champ-month-replay",
    ):
        require(freeze_bounds(root) == BOUNDS_LOCK.read_text(), "population changed")
        entries = bounds_population()
    else:
        lock = BLIND_LOCK if blind else LOCK
        require(freeze(root, blind=blind) == lock.read_text(), "population changed")
        entries = blind_population() if blind else population()
    return entries


def plan(root: Path, suite: str) -> list[dict]:
    """Freeze all populations and alternate order before any adapter call."""
    entries = _population(root, suite)
    jobs = []
    block = 0
    for name, (split, kind, seed) in entries.items():
        schedule = (
            ed.blocks(suite, name, kind, seed)
            if split in ED_LOCKS
            else blocks(suite, split, kind)
        )
        if suite == "champ-long" and name in ("weighted-503", "mixed28-503"):
            schedule = [(10000, 0, 1, "solve", final_arms(kind))]
        if suite == "champ-productivity-long" and name in (
            "weighted-503",
            "mixed31-509",
            "balanced-503",
        ):
            schedule = [_comparison(kind, 60000 if kind == "balanced" else 10000)]
        if suite == "champ-productivity-wall" and name in (
            "weighted-503",
            "targets-503",
            "mixed28-503",
            "mixed31-503",
        ):
            # Extra fixed-seed repeat, short cap and wider field.
            schedule = [
                *schedule,
                schedule[0],
                _comparison(kind, 100),
                _comparison(kind, 1000, wide=True),
            ]
        for cap, work, search, mode, arms in schedule:
            if suite.startswith(
                (
                    "champ-adapt-last",
                    "champ-productivity",
                    "champ-bounds",
                    "champ-month",
                    "champ-pref",
                    "champ-ed",
                )
            ):
                # Rotate the middle slot as well as reversing order across seeds.
                offset = (block // 2) % len(arms)
                arms = arms[offset:] + arms[:offset]
            for arm in reversed(arms) if block % 2 else arms:
                strategy, _, setting = arm.partition("/")
                config = setting if setting in SELECTORS else "portfolio"
                profile = (
                    setting
                    if setting and setting != "portfolio" and config == "portfolio"
                    else "default"
                )
                jobs.append(
                    {
                        "id": f"{len(jobs):04}",
                        "name": name,
                        "family": kind,
                        "split": split,
                        "data_seed": seed,
                        "seed": search,
                        "block": block,
                        "mode": mode,
                        "arm": "cpsat"
                        if strategy in ("matched", "native", "native-direct")
                        else "loki",
                        "strategy": strategy,
                        "entry": arm,
                        "config": config,
                        "profile": profile,
                        "trace": suite == "champ-trace",
                        "cap_ms": cap,
                        "work_limit": work,
                        "sha256": cases.digest(root / f"{name}.opb"),
                        "group": "days" if config == "days" else "",
                        "group_hash": cases.digest(root / f"{name}.days")
                        if config == "days"
                        else "",
                    }
                )
            block += 1
    require(jobs, "empty plan")
    return jobs


EXPERIMENTS = (
    "reset",
    "halve",
    "short",
    "free",
    "reset-free",
    "reset-short",
    "reset-short-free",
    "advice",
    "alternatives",
    "reset-advice",
    "reset-short-advice",
    "reset-short-free-advice",
    "reset-short-free-alternatives",
    "narrow",
    "narrow-short-free-alternatives",
    "narrow-short-free-advice",
    "narrow-short-free-alternatives-advice",
    "reset-short-free-alternatives-advice",
)
SELECTORS = (
    "portfolio",
    "adaptive",
    "off",
    "days",
    "keep",
    "repeat",
    "keep-repeat",
    "last",
    *EXPERIMENTS,
)
SUITES = (
    "champ-ed",
    "champ-ed-smoke",
    "champ-ed-starts",
    "champ-ed-priority",
    "champ-ed-compare",
    "champ-ed-holdout",
    "champ-ed-balanced",
    "champ-ed-exchange",
    "champ-ed-exchange-standard",
    "champ-ed-direct",
    "champ-pref-screen",
    "champ-pref-repeat",
    "champ-pref-blind",
    "champ-pref-work",
    "champ-month-screen",
    "champ-month-replay",
    "champ-month-blind",
    "champ-month-work",
    "champ-month-control",
    "champ-month-confirm",
    "champ-month-cross",
    "champ-bounds",
    "champ-bounds-wall",
    "champ-bounds-isolate",
    "champ-bounds-confirm",
    "champ-bounds-repeat",
    "champ-bounds-control",
    "champ-bounds-blind",
    "champ-bounds-work",
    "champ-bounds-ranked",
    "champ-bounds-cross",
    "champ-bounds-check",
    "champ-productivity-screen",
    "champ-productivity-combine",
    "champ-productivity-selection",
    "champ-productivity-rebuild",
    "champ-productivity-cross",
    "champ-productivity-size",
    "champ-productivity-small",
    "champ-productivity-confirm",
    "champ-productivity-wall",
    "champ-productivity-long",
    "champ-productivity-blind",
    "champ-adapt-last",
    "champ-adapt-last-wall",
    "champ-adapt-last-check",
    "champ-adapt-wall",
    "champ-adapt-base",
    "champ-adapt",
    "champ-confirm",
    "champ-refine",
    "champ-screen",
    "champ-base",
    "champ-trace",
    "champ-tune",
    "champ-interactions",
    "champ-control",
    "champ-final",
    "champ-long",
)
FINALIST = "guided"


def blocks(suite: str, split: str, kind: str) -> list:
    """Specify each budget independently, including stop-at-first witnesses."""
    if suite.startswith("champ-pref"):
        arms = ["partition/adaptive", "branch/adaptive"]
        if suite == "champ-pref-blind":
            return [(1000, 0, 1, "solve", [*arms, "matched", "native"])]
        if suite == "champ-pref-repeat":
            if kind not in ("mixed28", "mixed31", "targets"):
                return []
            return [(0, 1.6, 2, mode, arms) for mode in ("first", "solve")]
        work = 1.6 if kind.startswith("mixed") else 0.8
        return [(0, work, 1, mode, arms) for mode in ("first", "solve")]
    if suite.startswith("champ-month"):
        return _month(suite, split, kind)
    if suite.startswith("champ-bounds"):
        return _bounds(suite, split, kind)
    if suite.startswith("champ-productivity"):
        return _productivity(suite, split, kind)
    if suite.startswith("champ-adapt"):
        return _adaptation(suite, split, kind)
    return _initial(suite, split, kind)


def _month(suite: str, split: str, kind: str) -> list:
    arms = ["bounds/adaptive", "partition/adaptive"]
    if suite == "champ-month-blind":
        return [(1000, 0, 1, "solve", [*arms, "matched", "native"])]
    if suite == "champ-month-control":
        if kind not in ("mixed28", "mixed31", "shortage", "easy480", "short480"):
            return []
        if split not in ("control", "dev"):
            return []
        return [
            (ms, 0, seed, "solve", arms)
            for ms, seed in ((100, 1), (1000, 1), (1000, 2), (1000, 1))
        ]
    if split != "monthly" and (
        not kind.startswith("mixed") or split not in ("final", "blind", "bounds")
    ):
        return []
    work = 1.6 if kind.startswith("mixed") else 0.8
    if suite == "champ-month-screen":
        work = 0.4
    return [(0, work, 1, mode, arms) for mode in ("first", "solve")]


def _bounds(suite: str, split: str, kind: str) -> list:
    pair = [f"{final_arms(kind)[1]}/adaptive", "bounds/adaptive"]
    if suite == "champ-bounds-blind":
        return [(1000, 0, 1, "solve", [*pair, "matched", "native"])]
    if suite == "champ-bounds-control":
        if split == "control" or (split == "tune" and kind in ("weighted", "targets")):
            return [
                (cap, 0, seed, "solve", pair)
                for cap, seed in ((100, 1), (1000, 1), (1000, 2), (1000, 1))
            ]
        return []
    if suite in ("champ-bounds-confirm", "champ-bounds-repeat", "champ-bounds-work"):
        if suite == "champ-bounds-repeat":
            if kind != "targets":
                return []
            seeds = (1, 2)
        elif split in ("final", "bounds") and kind in (
            "weighted",
            "balanced",
            "permuted",
            "review",
            "targets",
            "mixed28",
            "mixed31",
        ):
            seeds = (1,)
        else:
            return []
        work = 1.6 if kind.startswith("mixed") else 0.8
        return [
            (0, work, seed, mode, pair) for seed in seeds for mode in ("first", "solve")
        ]
    return _bounds_screen(suite, split, kind)


def _bounds_screen(suite: str, split: str, kind: str) -> list:
    if suite == "champ-bounds-cross":
        ranked = kind in ("targets", "mixed28", "mixed31")
        arms = (
            ["guided-full/adaptive", "ranked-clauses/adaptive", "ranked-two/adaptive"]
            if ranked
            else ["guided/adaptive", "lp-clauses/adaptive", "level-two/adaptive"]
        )
        work = 1.6 if kind.startswith("mixed") else 0.8
        return [(0, work, 1, mode, arms) for mode in ("first", "solve")]
    if suite == "champ-bounds-isolate":
        if kind not in ("weighted", "balanced", "permuted", "review"):
            return []
        strategies = ["guided", "lp-clauses", "lp-clauses-full", "level-two"]
        arms = [f"{s}/adaptive" for s in strategies]
        return [(0, 0.8, 1, mode, arms) for mode in ("first", "solve")]
    if suite in ("champ-bounds-ranked", "champ-bounds-check"):
        group = "tune" if suite == "champ-bounds-ranked" else "final"
        if split != group or kind not in ("targets", "mixed28", "mixed31"):
            return []
        strategies = ["guided-full", "ranked-clauses", "ranked-two"]
        arms = [f"{s}/adaptive" for s in strategies]
        work = 0.8 if kind == "targets" else 1.6
        return [(0, work, 1, mode, arms) for mode in ("first", "solve")]
    if kind != "weighted":
        return []
    arms = ["guided/adaptive", "level-two/adaptive", "clause-rows/adaptive"]
    if suite == "champ-bounds-wall":
        return [(1000, 0, 1, "solve", [*arms, "matched", "native"])]
    arms.extend(["strong/adaptive", "level-two-full/adaptive", "reduced/adaptive"])
    return [(0, 0.8, 1, mode, arms) for mode in ("first", "solve")]


def _initial(suite: str, split: str, kind: str) -> list:
    main = (1000, 0, 1, "solve")
    first = (1000, 0, 1, "first")
    if suite == "champ-base" and split in ("dev", "control"):
        return [(*main, ["default", "matched", "native"])]
    if (
        suite == "champ-trace"
        and split in ("dev", "control")
        and kind
        in ("balanced", "permuted", "weighted", "review", "easy480", "short480")
    ):
        return [
            (
                *first,
                ["default", "lp", "full", "full-lp", "presolve", "no-lp", "matched"],
            )
        ]
    if (
        suite == "champ-screen"
        and (split == "dev" or kind in ("easy480", "short480"))
        and kind != "capacity"
    ):
        arms = [
            "default",
            "polarity",
            "activity",
            "coefficients",
            "relaxation",
            "objective",
        ]
        return [(*first, arms), (100, 0, 1, "solve", arms)]
    if (
        suite == "champ-tune"
        and split == "tune"
        and kind
        in (
            "balanced",
            "permuted",
            "weighted",
            "review",
            "tight",
            "shortage",
            "mixed28",
            "targets",
        )
    ):
        arms = ["default", "coefficients", "lp", "relaxation", "objective", "matched"]
        return [(100, 0, 1, "solve", arms), (*main, arms)]
    if (
        suite == "champ-refine"
        and (split == "tune" or kind in ("easy480", "short480"))
        and kind not in ("capacity", "spread")
    ):
        return [(*main, ["relaxation", "selective", "strong", "reduced"])]
    if (
        suite == "champ-confirm"
        and split == "tune"
        and kind in ("mixed28", "mixed31", "targets", "weighted", "balanced")
    ):
        return [(*main, ["guided", "guided-presolve", "guided-full"])]
    if suite == "champ-interactions":
        return _interactions(split, kind)
    return _final(suite, split, kind)


def _candidate(kind: str) -> str:
    if final_arms(kind)[1] == "guided-full":
        return "reset-short-free-alternatives-advice"
    return "short"


def _comparison(kind: str, cap: int, *, wide: bool = False) -> tuple:
    default, guided, matched, native = final_arms(kind)
    arms = [default, f"{guided}/last", f"{guided}/{_candidate(kind)}", matched, native]
    if wide:
        arms.extend(f"{guided}/{p}" for p in ("off", "portfolio", "keep-repeat"))
    return (cap, 0, 1, "solve", arms)


def _productivity(suite: str, split: str, kind: str) -> list:
    """Use independent serial caps and the same guided strategy per block."""
    guided = final_arms(kind)[1]
    if suite == "champ-productivity-blind":
        return [_comparison(kind, 1000)]
    if suite == "champ-productivity-long":
        return []
    if suite in ("champ-productivity-wall", "champ-productivity-confirm"):
        controls = ("easy480", "short480")
        if suite == "champ-productivity-wall" and kind in controls:
            return [_comparison(kind, 1000)]
        if split != "final" or kind not in (
            "weighted",
            "targets",
            "mixed28",
            "mixed31",
        ):
            return []
        arms = [f"{guided}/last", f"{guided}/{_candidate(kind)}"]
        if suite == "champ-productivity-wall":
            return [(1000, 0, seed, "solve", arms) for seed in (1, 2)]
        work = 1.6 if kind.startswith("mixed") else 0.8
        return [(0, work, 1, "solve", arms)]
    return _screen(suite, split, kind)


def _screen(suite: str, split: str, kind: str) -> list:
    """Keep single-policy screens separate from combinations and validation."""
    guided = final_arms(kind)[1]
    if suite == "champ-productivity-cross":
        if split != "tune" or kind not in ("weighted", "targets", "mixed28", "mixed31"):
            return []
        policies = (
            "last",
            "advice",
            "reset-short-free",
            "reset-short-free-advice",
            "reset-short-free-alternatives",
        )
        arms = [f"{guided}/{setting}" for setting in policies]
        work = 1.6 if kind.startswith("mixed") else 0.8
        return [(0, work, seed, "solve", arms) for seed in (1, 2)]
    if split != "final" or kind not in ("mixed28", "mixed31"):
        return []
    if suite == "champ-productivity-size":
        policies = ("last", "narrow")
    elif suite == "champ-productivity-small":
        policies = (
            "last",
            "narrow-short-free-alternatives",
            "narrow-short-free-advice",
            "narrow-short-free-alternatives-advice",
            "reset-short-free-alternatives-advice",
        )
    elif suite == "champ-productivity-selection":
        policies = ("last", "advice", "alternatives")
    elif suite == "champ-productivity-rebuild":
        policies = (
            "last",
            "reset-advice",
            "reset-short-advice",
            "reset-short-free-advice",
            "reset-short-free-alternatives",
        )
    elif suite == "champ-productivity-screen":
        policies = ("last", "reset", "halve", "short", "free")
    else:
        policies = ("last", "reset-free", "reset-short", "reset-short-free")
    arms = [f"{guided}/{setting}" for setting in policies]
    return [(0, 1.6, 1, "solve", arms)]


def _adaptation(suite: str, split: str, kind: str) -> list:
    """Compare LNS only, at equal work with the same initial guidance."""
    if kind not in ("weighted", "targets", "mixed28", "mixed31"):
        return []
    if suite.startswith("champ-adapt-last"):
        arms = [
            f"{final_arms(kind)[1]}/{s}" for s in ("portfolio", "keep-repeat", "last")
        ]
        if suite == "champ-adapt-last" and split in ("dev", "tune"):
            return [(0, 0.65, seed, "solve", arms) for seed in (1, 2)]
        if suite == "champ-adapt-last-wall" and split == "final":
            return [(1000, 0, seed, "solve", arms) for seed in (1, 2)]
        if (
            suite == "champ-adapt-last-check"
            and split == "final"
            and kind in ("mixed28", "mixed31")
        ):
            return [(0, 1.6, 1, "solve", arms)]
        return []
    if suite == "champ-adapt-wall":
        if split != "final":
            return []
        strategy = final_arms(kind)[1]
        arms = [f"{strategy}/portfolio", f"{strategy}/keep-repeat"]
        return [(1000, 0, seed, "solve", arms) for seed in (1, 2)]
    if split not in ("dev", "tune"):
        return []
    selectors = ["portfolio"]
    if suite == "champ-adapt":
        selectors.extend(["keep", "repeat", "keep-repeat"])
    arms = [f"{final_arms(kind)[1]}/{s}" for s in selectors]
    return [(0, 0.65, seed, "solve", arms) for seed in (1, 2)]


def _interactions(split: str, kind: str) -> list:
    if split == "control" and kind in ("easy480", "short480"):
        settings = ["profile", "no-phase", "no-repair", "no-lns"]
        return [
            (
                1000,
                0,
                1,
                "solve",
                [
                    f"{arm}/{setting}"
                    for setting in settings
                    for arm in ("default", FINALIST)
                ],
            )
        ]
    if split == "dev" and kind in ("balanced", "weighted"):
        return [
            (
                1000,
                0,
                1,
                "solve",
                [
                    f"{arm}/{setting}"
                    for setting in ("off", "portfolio", "days")
                    if setting != "days" or kind == "balanced"
                    for arm in ("default", FINALIST)
                ],
            )
        ]
    return []


def final_arms(kind: str) -> list[str]:
    """Use the stronger root for ranked goals and a capped root otherwise."""
    ranked = kind in ("tiny", "mixed28", "mixed31", "spread", "targets")
    return ["default", "guided-full" if ranked else FINALIST, "matched", "native"]


def _final(suite: str, split: str, kind: str) -> list:
    wall = final_arms(kind)
    pair = wall[:2]
    main = (1000, 0, 1, "solve")
    first = (1000, 0, 1, "first")
    if suite == "champ-control" and split == "control":
        if kind == "balanced":
            return [
                (1000, 0, s, "solve", [*wall, "default/days", FINALIST + "/days"])
                for s in (1, 2, 1)
            ]
        return [(*main, wall)]
    if suite == "champ-final" and split == "final":
        result = [(*main, wall)]
        if kind in ("weighted", "mixed28", "mixed31"):
            result.extend(
                [(*first, wall), (100, 0, 1, "solve", wall), (0, 1, 1, "solve", pair)]
            )
        if kind == "balanced":
            result.extend([(1000, 0, s, "solve", wall) for s in (2, 1)])
            result.extend(
                [(*first, wall), (100, 0, 1, "solve", wall), (0, 1, 1, "solve", pair)]
            )
        return result
    if suite == "champ-long" and split == "final" and kind == "balanced":
        return [(cap, 0, 1, "solve", wall) for cap in (10000, 60000)]
    return []
