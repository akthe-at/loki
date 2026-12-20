"""Rank equal-gain swaps inside an already certified ED repair."""

from collections.abc import Callable, Iterator

import screening
import workload
from checks import require


def _replacement_cost(
    s: workload.Schedule, released: set[int], changes: list
) -> Callable[[int, int, int], int | None]:
    """Build private calendars after the proposed repair, including fixed work."""
    people = {s.roster[i] for i in released} | {p for _, p in changes}
    work = {p: s.work[p].copy() for p in people}
    weeks = {p: s.weeks[p].copy() for p in people}
    loads = {p: list(s.loads[p]) for p in people}
    for i, q in changes:
        p = s.roster[i]
        work[p].remove(i)
        work[q].add(i)
        weeks[p][s.week[i]] -= 1
        weeks[q][s.week[i]] += 1
        for k, v in enumerate(s.attrs[i]):
            loads[p][k] -= v
            loads[q][k] += v

    cap = s.case["weekly"]

    def replace(p: int, i: int, j: int) -> int | None:
        """Return the change in saturated weeks, or None for an illegal swap."""
        if p not in s.eligible[j] or (work[p] & s.conflicts[j]) - {i}:
            return None
        if s.attrs[i] != s.attrs[j]:
            for k, (lo, hi) in enumerate(s.bands[p]):
                if not lo <= loads[p][k] - s.attrs[i][k] + s.attrs[j][k] <= hi:
                    return None
        a, b = s.week[i], s.week[j]
        if a == b:
            return 0
        if weeks[p][b] >= cap:
            return None
        return int(weeks[p][b] + 1 == cap) - int(weeks[p][a] == cap)

    return replace


def _neutral_swaps(
    s: workload.Schedule, released: set[int], after: dict
) -> Iterator[tuple]:
    """Consider each unordered pair once, in deterministic order."""
    ids = sorted(released)
    for i, p in after.items():
        for j in ids:
            if j in after and j <= i:
                continue
            q = after.get(j, s.roster[j])
            if (
                p == q
                or s.points[i][p] + s.points[j][q] != s.points[i][q] + s.points[j][p]
            ):
                continue
            churn = int(q != s.roster[i]) + int(p != s.roster[j]) - 1 - int(j in after)
            yield i, p, j, q, churn


def choose(
    s: workload.Schedule,
    released: set[int],
    changes: list,
    gain: int,
    *,
    flexible: bool,
) -> tuple:
    """Try one neutral swap touching at least one reassigned shift."""
    after = dict(changes)
    replace = _replacement_cost(s, released, changes)
    best = (0, 0)
    swap = None
    for i, p, j, q, churn in _neutral_swaps(s, released, after):
        if not flexible and churn >= 0:
            continue
        a = replace(p, i, j)
        if a is None:
            continue
        b = replace(q, j, i)
        if b is None:
            continue
        rank = (a + b, churn) if flexible else (churn, 0)
        if rank < best:
            best = rank
            swap = (i, j, p, q, a + b)
    if swap is None:
        return changes, 0, 0
    i, j, p, q, full = swap
    after[i], after[j] = q, p
    result = {i: p for i, p in sorted(after.items()) if s.roster[i] != p}
    require(screening.attains(s, result, gain), "invalid tied repair")
    return list(result.items()), len(result) - len(changes), full
