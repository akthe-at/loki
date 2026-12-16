"""Fairness-first construction for the synthetic ED benchmark."""

from collections import Counter
from collections.abc import Iterator
from itertools import combinations, combinations_with_replacement
from math import ceil, floor, gcd
from random import Random

import ed

DIMENSIONS = ("hours", "shifts", "nights", "weekends")
UNITS = (3, 1, 1, 1)


def attributes(slot: list) -> tuple:
    """Return the four contributions in DIMENSIONS order."""
    a, b, _ = slot
    return (b - a, 1, int(b > (a // 24 + 1) * 24), int(a // 24 % 7 >= 5))


def targets(case: dict) -> list:
    """Allocate equal contracts in proportion to available dates, not site count."""
    days = ed.WEEKS * 7
    available = [set(range(days)) - set(away) for away in case["away"]]
    sites = case["sites"]
    weights = [
        [len(d) for d in available],
        [
            sum(day + 1 in d for day in d) if set(s) & {"Site B", "Site C"} else 0
            for s, d in zip(sites, available, strict=True)
        ],
        [sum(day % 7 >= 5 for day in d) for d in available],
    ]
    totals = list(map(sum, zip(*map(attributes, case["slots"]), strict=True)))
    low, high = case["hours"]

    def shares(total: int, weights: list, lower: int, upper: int) -> list:
        # Water filling redistributes the share cut off by hard caps.
        left, right = 0.0, float(total)
        for _ in range(50):
            mid = (left + right) / 2
            values = [min(upper, max(lower, mid * w)) for w in weights]
            if sum(values) < total:
                left = mid
            else:
                right = mid
        return [round(x, 8) for x in values]

    hours = shares(totals[0], weights[0], low, high)
    nights = shares(totals[2], weights[1], 0, case["nights"])
    weekends = shares(totals[3], weights[2], 0, case["weekend"])
    # Relative to nine hours, each short C shift creates a three-hour deficit.
    deficit = sum(9 - (b - a) for a, b, s in case["slots"] if s == "Site C")
    extra = deficit / sum("Site C" in s for s in sites)
    premium = (
        (
            days * 12
            - sum(h for h, s in zip(hours, sites, strict=True) if s == ["Site A"])
        )
        / 4
        / sum(len(s) > 1 for s in sites)
    )
    bands = []
    for p, s in enumerate(sites):
        lengths = {b - a for site in s for a, b in ed.DAILY[site]}
        step = gcd(*lengths)
        count = (
            hours[p] / 12
            if s == ["Site A"]
            else (
                hours[p]
                + (extra if "Site C" in s else 0)
                - (premium if len(s) > 1 else 0)
            )
            / 9
        )
        values = (hours[p], count, nights[p], weekends[p])
        bands.append(
            [
                (floor(v / k) * k, ceil(v / k) * k)
                for v, k in zip(values, (step, 1, 1, 1), strict=True)
            ]
        )
    return bands


def excess(load: tuple | list, bands: list) -> tuple:
    """Measure the distance outside each target interval."""
    return tuple(
        max(lo - v, v - hi, 0) for v, (lo, hi) in zip(load, bands, strict=True)
    )


def measure(case: dict, roster: list, bands: list) -> dict:
    """Check the original intervals and score without incremental state."""
    report = ed.verify(dict(case, optimize=False), roster, None)
    errors = [
        excess([load[k] for k in DIMENSIONS], band)
        for load, band in zip(report["loads"], bands, strict=True)
    ]
    worst = list(map(max, zip(*errors, strict=True)))
    return {
        "penalty": sum(
            (e // u) ** 2 for row in errors for e, u in zip(row, UNITS, strict=True)
        ),
        "points": report["points"],
        "worst": worst,
        "total": list(map(sum, zip(*errors, strict=True))),
        "radius": max(ceil(e / u) for e, u in zip(worst, UNITS, strict=True)),
    }


def envelope(loads: list, bands: list) -> list:
    """Keep each individual excess at or below its achieved value."""
    return [
        [(lo - e, hi + e) for (lo, hi), e in zip(band, excess(load, band), strict=True)]
        for load, band in zip(loads, bands, strict=True)
    ]


class Schedule:
    """Incremental state shared by fairness and preference neighborhoods."""

    def __init__(self, case: dict, roster: list, bands: list) -> None:
        """Index feasible physicians, intervals and current workloads."""
        self.case = case
        self.roster = roster.copy()
        self.bands = bands
        slots = case["slots"]
        self.attrs = list(map(attributes, slots))
        self.week = [a // 168 for a, b, s in slots]
        self.work = [set() for _ in bands]
        self.weeks = [Counter() for _ in bands]
        for i, p in enumerate(roster):
            self.work[p].add(i)
            self.weeks[p][self.week[i]] += 1
        self.loads = [
            tuple(sum(self.attrs[i][k] for i in jobs) for k in range(4))
            for jobs in self.work
        ]
        self.eligible = [
            {p for p in range(len(bands)) if ed._available(case, slot, p)}
            for slot in slots
        ]
        longest = max(a[0] for a in self.attrs)
        self.conflicts = []
        for i, (a, b, _) in enumerate(slots):
            lo, hi = i, i + 1
            while lo and slots[lo - 1][0] + longest + case["rest"] > a:
                lo -= 1
            while hi < len(slots) and slots[hi][0] < b + case["rest"]:
                hi += 1
            self.conflicts.append(
                {j for j in range(lo, hi) if slots[j][1] + case["rest"] > a}
            )
        self.points = [
            [
                int(s == site) + 2 * (a % 24 // 8 == band)
                for site, band in case["preferred"]
            ]
            for a, b, s in slots
        ]

    def fits(self, p: int, i: int, old: int | None) -> bool:
        """Check calendar constraints for a transfer or replacement."""
        return (
            p in self.eligible[i]
            and (
                (old is not None and self.week[i] == self.week[old])
                or self.weeks[p][self.week[i]] < self.case["weekly"]
            )
            and not ((self.work[p] & self.conflicts[i]) - {old})
        )

    def penalty(self, p: int, load: tuple) -> int:
        """Penalize squared deviations, reserving a sentinel for hard limits."""
        h, c, n, w = load
        case = self.case
        if (
            not case["hours"][0] <= h <= case["hours"][1]
            or c > case["capacity"]
            or n > case["nights"]
            or w > case["weekend"]
        ):
            return 10**6
        return sum(
            (e // u) ** 2
            for e, u in zip(excess(load, self.bands[p]), UNITS, strict=True)
        )

    def move(self, i: int, q: int, j: int | None = None) -> None:
        """Commit a transfer or exchange already checked for feasibility."""
        p = self.roster[i]
        for k, src, dst in ((i, p, q), (j, q, p)):
            if k is None:
                continue
            self.roster[k] = dst
            self.work[src].remove(k)
            self.work[dst].add(k)
            self.weeks[src][self.week[k]] -= 1
            self.weeks[dst][self.week[k]] += 1
            self.loads[src] = tuple(
                x - y for x, y in zip(self.loads[src], self.attrs[k], strict=True)
            )
            self.loads[dst] = tuple(
                x + y for x, y in zip(self.loads[dst], self.attrs[k], strict=True)
            )

    def repair(self, limit: int = 1000) -> int:
        """Sample pairs involving a violation and accept non-worsening moves."""
        rng = Random(1)  # noqa: S311 - deterministic neighborhood order
        costs = [self.penalty(p, x) for p, x in enumerate(self.loads)]
        for _ in range(limit):
            bad = [p for p, v in enumerate(costs) if v]
            if not bad:
                break
            p = rng.choice(bad)
            q = rng.randrange(len(costs))
            if p == q:
                continue
            choices = self._choices(p, q, costs, rng)
            if choices:
                _gain, _, i, j, costs[p], costs[q] = max(choices)
                if i is None:
                    self.move(j, p)
                else:
                    self.move(i, q, j)
        return sum(costs)

    def _choices(self, p: int, q: int, costs: list, rng: Random) -> list:
        # Try one representative of each feasible attribute change.
        choices = []
        seen = set()
        for i in [None, *sorted(self.work[p])]:
            for j in [None, *sorted(self.work[q])]:
                a = self.attrs[i] if i is not None else (0,) * 4
                b = self.attrs[j] if j is not None else (0,) * 4
                if a == b or (a, b) in seen:
                    continue
                if (i is not None and not self.fits(q, i, j)) or (
                    j is not None and not self.fits(p, j, i)
                ):
                    continue
                seen.add((a, b))
                delta = tuple(x - y for x, y in zip(a, b, strict=True))
                left = self.penalty(
                    p,
                    tuple(x - y for x, y in zip(self.loads[p], delta, strict=True)),
                )
                right = self.penalty(
                    q,
                    tuple(x + y for x, y in zip(self.loads[q], delta, strict=True)),
                )
                gain = costs[p] + costs[q] - left - right
                if gain >= 0:
                    choices.append((gain, rng.random(), i, j, left, right))
        return choices

    def _packs(self, p: int, size: int) -> Iterator[tuple]:
        groups = {}
        for i in sorted(self.work[p]):
            groups.setdefault(self.attrs[i], []).append(i)
        for keys in combinations_with_replacement(groups, size):
            attrs = tuple(map(sum, zip(*keys, strict=True)))
            yield attrs, keys, groups

    def _pick(self, keys: tuple, groups: dict, q: int, removed: list) -> list | None:
        for i in groups[keys[0]]:
            if (
                not self.fits(q, i, None)
                or i in removed
                or self.weeks[q][self.week[i]]
                + sum(self.week[k] == self.week[i] for k in removed)
                >= self.case["weekly"]
            ):
                continue
            if len(keys) == 1:
                return [i]
            tail = self._pick(keys[1:], groups, q, [*removed, i])
            if tail:
                return [i, *tail]
        return None

    def _trade(self, p: int, q: int, size: int) -> bool:
        before = self.penalty(p, self.loads[p]) + self.penalty(q, self.loads[q])
        for a, ka, ga in self._packs(p, size):
            for b, kb, gb in self._packs(q, size + 1):
                if abs(a[0] - b[0]) > 6:
                    continue
                delta = tuple(x - y for x, y in zip(a, b, strict=True))
                left = tuple(x - y for x, y in zip(self.loads[p], delta, strict=True))
                right = tuple(x + y for x, y in zip(self.loads[q], delta, strict=True))
                if self.penalty(p, left) + self.penalty(q, right) >= before:
                    continue
                if (first := self._pick(ka, ga, q, [])) and (
                    second := self._pick(kb, gb, p, [])
                ):
                    for i in first:
                        self.move(i, q)
                    for i in second:
                        self.move(i, p)
                    return True
        return False

    def bundles(self) -> None:
        """Trade two short shifts for a long one, or three for two."""
        for p, x in enumerate(self.loads):
            if not self.penalty(p, x):
                continue
            for size in (1, 2):
                if any(
                    self._trade(p, q, size) or self._trade(q, p, size)
                    for q in range(len(self.loads))
                    if p != q
                ):
                    break

    def flexible(self, span: int, *, neutral: bool = False) -> None:
        """Allow a change of shift type when both new loads remain in band."""

        def allowed(p: int, old: tuple) -> set:
            key = (p, old)
            if key not in cache:
                cache[key] = {
                    new
                    for new in kinds
                    if self.penalty(
                        p,
                        tuple(
                            x - y + z
                            for x, y, z in zip(self.loads[p], old, new, strict=True)
                        ),
                    )
                    == 0
                }
            return cache[key]

        cache = {}
        kinds = set(self.attrs)
        width = span * ed.WEEK_SLOTS
        for start in range(0, len(self.attrs), width):
            for i, j in combinations(
                range(start, min(start + width, len(self.attrs))), 2
            ):
                p, q = self.roster[i], self.roster[j]
                a, b = self.points[i], self.points[j]
                if p == q or a[q] + b[p] + neutral <= a[p] + b[q]:
                    continue
                x, y = self.attrs[i], self.attrs[j]
                if (
                    y in allowed(p, x)
                    and x in allowed(q, y)
                    and self.fits(p, j, i)
                    and self.fits(q, i, j)
                ):
                    self.move(i, q, j)
                    if x != y:
                        for k in kinds:
                            cache.pop((p, k), None)
                            cache.pop((q, k), None)
