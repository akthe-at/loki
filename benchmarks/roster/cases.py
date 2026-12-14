"""Versioned synthetic inputs. One slot per required worker, times in hours."""

from itertools import combinations, product
from random import Random

VERSION = 2


def generate(kind, seed, days=1, people=2, sites=1):
    rng = Random(seed)
    staff = [chr(65 + i) if i < 26 else f"P{i}" for i in range(people)]
    night = staff[1:] if kind != "scarce" else [staff[1]]
    if kind == "alternate":
        night = staff
    slots = {}
    for d, site, role in product(range(days), range(sites), ["D", "N"]):
        start = 24 * d + (12 if role == "N" else 0)
        slots[f"{d}.{site}.{role}"] = dict(
            start=start, end=start + 12, site=site, role=role, need=1
        )
    absent = {"B": list(slots)} if kind in ("absent", "vacancies") else {}
    if kind in ("slack", "tight", "scarce"):
        absent = {p: rng.sample(list(slots), len(slots) // 6) for p in staff}
    previous = {}
    if kind == "repair":
        previous = {
            s: staff[2 * v["site"] + int(v["role"] == "N")] for s, v in slots.items()
        }
        absent = {"B": [f"{rng.randrange(days)}.0.N"]}
    return dict(
        version=VERSION,
        seed=seed,
        kind=kind,
        staff=staff,
        slots=slots,
        eligible={"D": staff, "N": night},
        unavailable=absent,
        locks={"0.0.N": "A"} if kind == "impossible" else {},
        previous=previous,
        rest=12,
        full=kind in ("full", "absent", "impossible"),
        objectives=["maximize coverage"],
    )


def check(case, roster, score):
    """Read only original data and exported slot -> worker IDs."""
    slots = case["slots"]
    if roster.keys() != slots.keys():
        raise ValueError(f"slot IDs {roster.keys() ^ slots.keys()}")
    worked = {p: [] for p in case["staff"]}
    covered = 0
    for s, p in roster.items():
        slot = slots[s]
        if s in case["locks"] and p != case["locks"][s]:
            raise ValueError(f"lock {s} requires {case['locks'][s]}")
        if p is None:
            if case["full"]:
                raise ValueError(f"uncovered {s}")
            continue
        if p not in case["eligible"][slot["role"]]:
            raise ValueError(f"ineligible {p} {s}")
        if s in case["unavailable"].get(p, []):
            raise ValueError(f"unavailable {p} {s}")
        worked[p].append(s)
        covered += 1
    for p, ids in worked.items():
        ids.sort(key=lambda s: slots[s]["start"])
        for a, b in zip(ids, ids[1:]):
            gap = slots[b]["start"] - slots[a]["end"]
            if gap < case["rest"]:
                rule = "overlap" if gap < 0 else "rest"
                raise ValueError(f"{rule} {p} {a} {b}")
    if covered != score:
        raise ValueError(f"claimed {score}, counted {covered}")
    return covered


def enumerate_best(case):
    best = None
    for pair in product([None, *case["staff"]], repeat=len(case["slots"])):
        n = sum(p is not None for p in pair)
        try:
            check(case, dict(zip(case["slots"], pair)), n)
        except ValueError:
            continue
        best = max(best or 0, n)
    return best


def encode(case):
    slots = case["slots"]
    ids = list(product(slots, case["staff"]))
    x = {key: i for i, key in enumerate(ids, 1)}
    rows = []

    def row(indices, sign, rhs):
        rows.append(" ".join(f"{sign}1 x{i}" for i in indices) + f" >= {rhs} ;")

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
    for a, b in combinations(slots, 2):
        left, right = slots[a], slots[b]
        if (
            max(left["start"], right["start"])
            < min(left["end"], right["end"]) + case["rest"]
        ):
            for p in case["staff"]:
                row([x[a, p], x[b, p]], "-", -1)
    header = f"* #variable= {len(ids)} #constraint= {len(rows)}"
    goal = "min: " + " ".join(f"-1 x{i}" for i in x.values()) + " ;"
    return "\n".join([header, goal, *rows, ""]), ids


def self_test():
    for kind, best in [
        ("full", 2),
        ("absent", None),
        ("vacancies", 1),
        ("impossible", None),
        ("alternate", 2),
    ]:
        assert enumerate_best(generate(kind, 0)) == best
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
            assert reason in str(error), error
        else:
            raise AssertionError(reason)
