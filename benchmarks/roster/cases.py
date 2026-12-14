"""Versioned synthetic inputs. One slot per required worker, times in hours."""

import hashlib
import json
from collections.abc import Callable, Iterator
from itertools import combinations, pairwise, product
from pathlib import Path
from random import Random

from checks import require

VERSION = 2


def generate(
    kind: str, seed: int, days: int = 1, people: int = 2, sites: int = 1
) -> dict:
    """Generate a deterministic roster with one worker per slot."""
    rng = Random(seed)  # noqa: S311 - reproducible synthetic data
    staff = [chr(65 + i) if i < 26 else f"P{i}" for i in range(people)]
    night = staff[1:] if kind != "scarce" else [staff[1]]
    if kind == "alternate":
        night = staff
    slots = {}
    for d, site, role in product(range(days), range(sites), ["D", "N"]):
        start = 24 * d + (12 if role == "N" else 0)
        slots[f"{d}.{site}.{role}"] = {
            "start": start,
            "end": start + 12,
            "site": site,
            "role": role,
            "need": 1,
        }
    absent = {"B": list(slots)} if kind in ("absent", "vacancies") else {}
    if kind in ("slack", "tight", "scarce"):
        absent = {p: rng.sample(list(slots), len(slots) // 6) for p in staff}
    previous = {}
    if kind == "repair":
        previous = {
            s: staff[2 * v["site"] + int(v["role"] == "N")] for s, v in slots.items()
        }
        absent = {"B": [f"{rng.randrange(days)}.0.N"]}
    return {
        "version": VERSION,
        "seed": seed,
        "kind": kind,
        "staff": staff,
        "slots": slots,
        "eligible": {"D": staff, "N": night},
        "unavailable": absent,
        "locks": {"0.0.N": "A"} if kind == "impossible" else {},
        "previous": previous,
        "rest": 12,
        "full": kind in ("full", "absent", "impossible"),
        "objectives": ["maximize coverage"],
    }


def check(case: dict, roster: dict[str, str | None], score: int) -> int:
    """Read only original data and exported slot -> worker IDs."""
    slots = case["slots"]
    if roster.keys() != slots.keys():
        msg = f"slot IDs {roster.keys() ^ slots.keys()}"
        raise ValueError(msg)
    worked = {p: [] for p in case["staff"]}
    covered = 0
    for s, p in roster.items():
        slot = slots[s]
        if s in case["locks"] and p != case["locks"][s]:
            msg = f"lock {s} requires {case['locks'][s]}"
            raise ValueError(msg)
        if p is None:
            if case["full"]:
                msg = f"uncovered {s}"
                raise ValueError(msg)
            continue
        if p not in case["eligible"][slot["role"]]:
            msg = f"ineligible {p} {s}"
            raise ValueError(msg)
        if s in case["unavailable"].get(p, []):
            msg = f"unavailable {p} {s}"
            raise ValueError(msg)
        worked[p].append(s)
        covered += 1
    _workloads(case, worked)
    _check_rest(worked, slots, case["rest"])
    covered = _score(case, roster, covered)
    if covered != score:
        msg = f"claimed {score}, counted {covered}"
        raise ValueError(msg)
    return covered


def _workloads(case: dict, worked: dict) -> None:
    slots = case["slots"]
    for person, cap in case.get("capacity", {}).items():
        require(len(worked[person]) <= cap, f"capacity {person}")
    for person, floor in case.get("minimum", {}).items():
        require(len(worked[person]) >= floor, f"minimum {person}")
    if "night_limit" in case:
        for person, shifts in worked.items():
            nights = {slots[s]["start"] // 24 for s in shifts if slots[s]["start"] % 24}
            for day in nights:
                require(
                    not all(day + i in nights for i in range(case["night_limit"] + 1)),
                    f"night sequence {person} {day}",
                )


def _score(case: dict, roster: dict, covered: int) -> int:
    if case.get("weighted"):
        return sum(case["points"][s][p] for s, p in roster.items() if p is not None)
    if "preferred" in case:
        return sum(p in case["preferred"][s] for s, p in roster.items())
    return covered


def _check_rest(worked: dict[str, list[str]], slots: dict, rest: int) -> None:
    for p, ids in worked.items():
        ids.sort(key=lambda s: slots[s]["start"])
        for a, b in pairwise(ids):
            gap = slots[b]["start"] - slots[a]["end"]
            if gap < rest:
                rule = "overlap" if gap < 0 else "rest"
                msg = f"{rule} {p} {a} {b}"
                raise ValueError(msg)


def enumerate_best(case: dict) -> int | None:
    """Find the best feasible coverage by enumeration on tiny inputs."""
    best = None
    for pair in product([None, *case["staff"]], repeat=len(case["slots"])):
        n = sum(p is not None for p in pair)
        try:
            check(case, dict(zip(case["slots"], pair, strict=True)), n)
        except ValueError:
            continue
        best = max(best or 0, n)
    return best


def encode(case: dict) -> tuple[str, list[tuple[str, str]]]:
    """Return OPB text and the corresponding slot and worker IDs."""
    slots = case["slots"]
    ids = list(product(slots, case["staff"]))
    rng = Random(case.get("permutation", 0))  # noqa: S311 - equivalent orderings
    if case.get("permutation"):
        rng.shuffle(ids)
    x = {key: i for i, key in enumerate(ids, 1)}
    rows = []

    def row(indices: list[int], sign: str, rhs: int) -> None:
        rows.append(" ".join(f"{sign}1 x{i}" for i in indices) + f" >= {rhs} ;")

    _staffing(case, x, row)
    for (a, b), p in product(_incompatible(slots, case["rest"]), case["staff"]):
        row([x[a, p], x[b, p]], "-", -1)
    _quotas(case, x, row)
    if case.get("permutation"):
        rng.shuffle(rows)
    header = f"* #variable= {len(ids)} #constraint= {len(rows)}"
    if case["objectives"]:
        rows.insert(0, _objective(case, x))
    return "\n".join([header, *rows, ""]), ids


def _staffing(case: dict, x: dict, row: Callable) -> None:
    slots = case["slots"]
    for s, slot in slots.items():
        group = [x[s, p] for p in case["staff"]]
        row(group, "-", -slot["need"])
        if case["full"]:
            row(group, "+", slot["need"])
        if s in case["locks"]:
            row([x[s, case["locks"][s]]], "+", 1)
        for p in case["staff"]:
            if p not in case["eligible"][slot["role"]] or s in case["unavailable"].get(
                p, []
            ):
                row([x[s, p]], "-", 0)


def _quotas(case: dict, x: dict, row: Callable) -> None:
    slots = case["slots"]
    for p, cap in case.get("capacity", {}).items():
        row([x[s, p] for s in slots], "-", -cap)
    for p, floor in case.get("minimum", {}).items():
        row([x[s, p] for s in slots], "+", floor)
    if "night_limit" in case:
        limit = case["night_limit"]
        for d in range(case["days"] - limit):
            nights = [
                s
                for s, v in slots.items()
                if v["start"] % 24 and d <= v["start"] // 24 <= d + limit
            ]
            for p in case["staff"]:
                row([x[s, p] for s in nights], "-", -limit)


def _objective(case: dict, x: dict) -> str:
    goal = "min: " + " ".join(f"-1 x{i}" for i in x.values()) + " ;"
    if case.get("weighted"):
        terms = [
            f"{-case['points'][s][p]:+} x{i}"
            for (s, p), i in x.items()
            if case["points"][s][p]
        ]
        return "min: " + " ".join(terms) + " ;"
    if "preferred" in case:
        terms = [
            f"-1 x{x[s, p]}" for s, people in case["preferred"].items() for p in people
        ]
        goal = "min: " + " ".join(terms) + " ;"
    return goal


def self_test() -> None:
    """Check known optima, alternate witnesses and individual rule violations."""
    for kind, best in [
        ("full", 2),
        ("absent", None),
        ("vacancies", 1),
        ("impossible", None),
        ("alternate", 2),
    ]:
        require(enumerate_best(generate(kind, 0)) == best, "incorrect tiny optimum")
    vectors = enumerate_vectors(fairness_case("trace"), "spread")
    full, partial = [-3, 2, 1], [-2, 1, 0]
    require(min(vectors) == full and partial in vectors, "priority order")
    require(3 + sum(full[:2]) == 3 + sum(partial[:2]) == 2, "weighted tie")
    require(
        min(enumerate_vectors(fairness_case("choice"), "targets")) == [-3, 0, 0],
        "targets",
    )
    a, b = "0.0.D", "0.0.N"
    base = generate("alternate", 0)
    legal = {a: "A", b: "B"}
    check(base, legal, 2)
    check(base, {a: "B", b: "A"}, 2)
    multi = generate("slack", 0, sites=2)
    both = dict.fromkeys(multi["slots"])
    both[a] = both["0.1.D"] = "A"
    for case, roster, score, reason in [
        (multi, both, 2, "overlap"),
        (base, {a: "B", b: "B"}, 2, "rest"),
        (generate("full", 0), {a: "B", b: "A"}, 2, "ineligible"),
        (generate("absent", 0), legal, 2, "unavailable"),
        (generate("full", 0), {a: "A", b: None}, 1, "uncovered"),
        (dict(base, locks={a: "A"}), {a: None, b: "B"}, 1, "lock"),
        (base, legal, 1, "claimed"),
    ]:
        try:
            check(case, roster, score)
        except ValueError as error:
            require(reason in str(error), error)
        else:
            raise AssertionError(reason)


def coverage_case(kind: str, *, fixed: bool = False) -> dict:
    """Two sites for 120 days. Only B can cover the last two nights in tight."""
    case = generate(kind, 0, 120, 5, 2)
    if kind == "short480":
        case["unavailable"] = {p: ["119.0.N", "119.1.N"] for p in "CDE"}
    case["full"] = fixed
    if fixed:
        case["objectives"] = []
    return case


def fairness_case(kind: str) -> dict:
    """Three separated shifts with one preference and an unavailable worker."""
    case = generate(kind, 0, 3, 3)
    slots = {s: v for s, v in case["slots"].items() if v["role"] == "D"}
    case["slots"] = slots
    case["unavailable"] = {"C": list(slots)}
    case["capacity"] = {"A": 2, "B": 1 if kind == "trace" else 2, "C": 3}
    if kind == "trace":
        for s in list(slots)[1:]:
            slots[s]["role"] = "special"
        case["eligible"]["special"] = ["A", "C"]
    if kind == "short":
        case["unavailable"]["B"] = list(slots)
    case["targets"] = {"A": 1, "B": 2, "C": 0}
    case["avoid"] = {"2.0.D": "A"}
    case["objectives"] = ["maximize coverage", "fairness", "avoid"]
    return case


def violations(case: dict, roster: dict, variant: str) -> dict:
    """Recount from worker IDs, including zero-load staff."""
    loads = {p: list(roster.values()).count(p) for p in case["staff"]}
    report = {"vacancies": [s for s, p in roster.items() if p is None], "loads": loads}
    if "targets" in case:
        misses = {p: abs(n - case["targets"][p]) for p, n in loads.items()}
        avoid = {s: p for s, p in case["avoid"].items() if roster[s] == p}
        spread = max(loads.values()) - min(loads.values())
        report.update(
            misses=misses,
            spread=spread,
            avoid=avoid,
            vector=[
                -sum(loads.values()),
                spread if variant == "spread" else max(misses.values()),
                len(avoid),
            ],
        )
    return report


def enumerate_vectors(case: dict, variant: str) -> list[list[int]]:
    """Enumerate legal assignments without consulting any model variables."""
    vectors = []
    for values in product([None, *case["staff"]], repeat=len(case["slots"])):
        roster = dict(zip(case["slots"], values, strict=True))
        try:
            check(case, roster, sum(p is not None for p in values))
        except ValueError:
            continue
        vectors.append(violations(case, roster, variant)["vector"])
    return vectors


def _incompatible(slots: dict, rest: int) -> Iterator[tuple[str, str]]:
    for a, b in combinations(slots, 2):
        left, right = slots[a], slots[b]
        if max(left["start"], right["start"]) < min(left["end"], right["end"]) + rest:
            yield a, b


def digest(path: Path) -> str:
    """Compute the SHA-256 identity of a saved file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path: Path, value: object) -> None:
    """Write a human-readable JSON artifact."""
    path.write_text(json.dumps(value, indent=2) + "\n")


def make_input(root: Path, name: str, case: dict) -> None:
    """Save source data and the matched model for both solvers."""
    text, ids = encode(case)
    save(root / f"{name}.json", {"case": case, "assignments": ids})
    (root / f"{name}.opb").write_text(text)
