"""Workload prices for zero-penalty ED preference repairs."""

from collections import defaultdict
from itertools import accumulate
from random import Random

import trades
import workload
from checks import require

# Keep common fractions in hours and shift counts exact. Any scale is safe.
SCALE = 360360


def estimate(s: workload.Schedule) -> list[tuple]:
    """Fit prices on fractional counts by site, preference band and workload."""
    from ortools.linear_solver import pywraplp

    model = pywraplp.Solver.CreateSolver("GLOP")
    groups = defaultdict(list)
    for i, (a, _, site) in enumerate(s.case["slots"]):
        groups[site, a % 24 // 8, s.attrs[i]].append(i)
    bounds = [[model.RowConstraint(lo, hi, "") for lo, hi in band] for band in s.bands]
    objective = model.Objective()
    objective.SetMaximization()
    for (site, _, attrs), ids in groups.items():
        row = model.RowConstraint(len(ids), len(ids), "")
        for p, sites in enumerate(s.case["sites"]):
            if site not in sites:
                continue
            x = model.NumVar(0, model.infinity(), "")
            row.SetCoefficient(x, 1)
            for a, limit in zip(attrs, bounds[p], strict=True):
                if a:
                    limit.SetCoefficient(x, a)
            objective.SetCoefficient(x, s.points[ids[0]][p])
    if model.Solve() != model.OPTIMAL:
        return [(0, 0, 0, 0)] * len(s.work)
    return [tuple(round(SCALE * r.dual_value()) for r in row) for row in bounds]


class Prices:
    """Recompute the upper bound in integers for arbitrary signed prices."""

    def __init__(self, s: workload.Schedule, prices: list[tuple]) -> None:
        """Charge workload at its more expensive endpoint and price each shift."""
        require(all(type(v) is int for row in prices for v in row), "noninteger price")
        require(
            all(a[0] % 3 == 0 for a in s.attrs)
            and all(lo % 3 == hi % 3 == 0 for (lo, hi), *_ in s.bands),
            "expected three-hour workload units",
        )
        self.prices = prices
        total = sum(
            max(v * lo, v * hi)
            for row, band in zip(prices, s.bands, strict=True)
            for v, (lo, hi) in zip(row, band, strict=True)
        )
        self.cost = []
        cache = {}
        for i, (a, _, site) in enumerate(s.case["slots"]):
            key = site, a % 24 // 8, s.attrs[i]
            if key not in cache:
                cache[key] = [
                    SCALE * s.points[i][p]
                    - sum(v * x for v, x in zip(row, s.attrs[i], strict=True))
                    for p, row in enumerate(prices)
                ]
            values = cache[key]
            best = max(map(values.__getitem__, s.eligible[i]))
            total += best
            self.cost.append([best - v for v in values])
        self.upper = total // SCALE

    def unused(self, s: workload.Schedule, p: int) -> bool:
        """Check for slack towards a more expensive workload endpoint."""
        return any(
            (v > 0 and x < hi) or (v < 0 and x > lo)
            for v, x, (lo, hi) in zip(
                self.prices[p], s.loads[p], s.bands[p], strict=True
            )
        )


class Selector:
    """Target contributors to the gap without constraining the eventual repair."""

    def __init__(self, s: workload.Schedule, scores: list, prices: Prices) -> None:
        """Share the existing release sampler for shifts without open alternatives."""
        self.s = s
        self.masked = [
            [
                v if score >= 0 else float("inf")
                for v, score in zip(row, points, strict=True)
            ]
            for row, points in zip(prices.cost, scores, strict=True)
        ]
        self.prices = prices
        self.fallback = trades.Scarcity(s, scores, policy="return")
        self.last = None
        self.options = {}

    def select(self, rng: Random, count: int) -> tuple:
        """Sample an assignment with positive cost or a physician with slack."""
        s = self.s
        cost = self.prices.cost
        if self.last != s.roster:
            self.last = s.roster.copy()
            self.bad = [i for i, p in enumerate(s.roster) if cost[i][p] > 0]
            self.slack = [p for p in range(len(s.work)) if self.prices.unused(s, p)]
            self.options.clear()
        people = set(range(len(s.work)))
        i = None
        if not self.bad or (self.slack and rng.randrange(4) == 0):
            if not self.slack:
                return self.fallback.select(rng, count)
            p = rng.choice(self.slack)
            team = [p, *rng.sample(sorted(people - {p}), 3)]
        else:
            i = rng.choice(self.bad)
            p = s.roster[i]
            if i not in self.options:
                self.options[i] = [
                    q
                    for q in sorted(s.eligible[i])
                    if cost[i][q] < cost[i][p] and s.fits(q, i, None)
                ]
            if not self.options[i]:
                return self.fallback.select(rng, count)
            q = rng.choice(self.options[i])
            team = [p, q, *rng.sample(sorted(people - {p, q}), 2)]

        return team, self._release(team, i, rng, count), None

    def _release(self, team: list, i: int | None, rng: Random, count: int) -> set:
        released = set()
        for doctor in team:
            picks = self._rank(doctor, team, rng, count)
            if i is not None and doctor == team[0] and i not in picks:
                picks[-1] = i
            released.update(picks)
        return released

    def _rank(self, owner: int, team: list, rng: Random, count: int) -> list:
        """Keep one random pick after ranking by best adjusted transfer gain."""
        a, b, c = (p for p in team if p != owner)

        def gain(i: int) -> float:
            row = self.masked[i]
            return row[owner] - min(row[a], row[b], row[c])

        jobs = sorted(self.s.work[owner])
        rng.shuffle(jobs)
        jobs.sort(key=gain, reverse=True)
        if len(jobs) <= count:
            return jobs
        return [*jobs[: count - 1], rng.choice(jobs[count - 1 :])]


def check(case: dict, bands: list, prices: list, *, duration: bool = False) -> int:
    """Verify a saved certificate directly from ungrouped ED shifts and eligibility."""
    import ed

    require(all(type(v) is int for row in prices for v in row), "noninteger price")
    total = 0
    for band, row in zip(bands, prices, strict=True):
        for (lo, hi), v in zip(band, row, strict=True):
            total += v * (hi if v > 0 else lo)
        require(band[0][0] % 3 == band[0][1] % 3 == 0, "unaligned band")
    tariffs = []
    for slot in case["slots"]:
        a, b, site = slot
        require((b - a) % 3 == 0, "unaligned duration")
        attrs = workload.attributes(slot)
        best = None
        for p, (preferred, band) in enumerate(case["preferred"]):
            if ed._available(case, slot, p):
                points = (site == preferred) + 2 * (a % 24 // 8 == band)
                value = SCALE * points - sum(
                    x * v for x, v in zip(attrs, prices[p], strict=True)
                )
                best = value if best is None else max(best, value)
        require(best is not None, "uncovered shift")
        total += best
        if duration:
            tariffs.append(best)
    if duration:
        total = min(total, _duration_bound(case, bands, tariffs))
    return total // SCALE


def _duration_bound(case: dict, bands: list, tariffs: list) -> int:
    """Price coverage once, then maximize each physician's net points separately."""
    import ed

    # Every eligible job belongs to one of these four disjoint classes.
    kinds = {(6, 0): 0, (9, 0): 1, (9, 1): 2, (12, 0): 3}
    values = [[[] for _ in kinds] for _ in bands]
    for slot, price in zip(case["slots"], tariffs, strict=True):
        a, _b, site = slot
        length, _, night, _ = workload.attributes(slot)
        require((length, night) in kinds, "unsupported ED shift class")
        k = kinds[length, night]
        for p, (preferred, band) in enumerate(case["preferred"]):
            if ed._available(case, slot, p):
                points = (site == preferred) + 2 * (a % 24 // 8 == band)
                values[p][k].append(SCALE * points - price)
    total = sum(tariffs)
    for groups, band in zip(values, bands, strict=True):
        prefix = [list(accumulate(sorted(g, reverse=True), initial=0)) for g in groups]
        total += _best_load(prefix, band, case["capacity"])
    return total


def _best_load(prefix: list, band: list, capacity: int) -> int:
    """Maximize top-k sums under integer hours, shifts and night limits."""
    (lo, hi), (few, many), (nlo, nhi), _ = band
    short, day, night, long = prefix
    best = None
    for n in range(few, min(many, capacity) + 1):
        # Hours = 9*n + 3*(long count - short count).
        for delta in range(-((9 * n - lo) // 3), (hi - 9 * n) // 3 + 1):
            for a in range(max(0, -delta), min(len(short), len(long) - delta)):
                regular = n - 2 * a - delta
                for c in range(
                    max(nlo, regular - len(day) + 1),
                    min(nhi + 1, len(night), regular + 1),
                ):
                    score = short[a] + long[a + delta] + night[c] + day[regular - c]
                    best = score if best is None else max(score, best)
    require(best is not None, "no feasible duration counts")
    return best
