"""Redundant duration-count bounds for four-physician ED repairs."""

from itertools import combinations

import workload
from checks import require

LENGTHS = (6, 9, 12)
Pattern = tuple[int, int, int]


def _patterns(
    s: workload.Schedule, p: int, released: set, groups: list
) -> set[Pattern]:
    """Relax calendar, night and weekend rows, keeping counts and hours."""
    fixed = s.work[p] - released
    hours = sum(s.attrs[i][0] for i in fixed)
    (lo, hi), (few, many) = s.bands[p][:2]
    low, high = s.case["hours"]
    lo, hi = max(lo, low) - hours, min(hi, high) - hours
    short, normal, long = map(len, groups)
    result = set()
    for n in range(
        max(0, few - len(fixed)), min(many, s.case["capacity"]) - len(fixed) + 1
    ):
        # hours = 9*n + 3*(long - short)
        for delta in range(-((9 * n - lo) // 3), (hi - 9 * n) // 3 + 1):
            for a in range(max(0, -delta), min(short, long - delta) + 1):
                b = n - 2 * a - delta
                if 0 <= b <= normal:
                    result.add((a, b, a + delta))
    return result


def _pairs(left: set[Pattern], right: set[Pattern]) -> dict:
    """Index both physicians' possible patterns by their combined demand."""
    pairs = {}
    for a in left:
        for b in right:
            key = (a[0] + b[0], a[1] + b[1], a[2] + b[2])
            pairs.setdefault(key, []).append((a, b))
    return pairs


def _supported(domains: list, total: tuple) -> list:
    """Keep both halves of every four-way partition of released shifts."""
    left = _pairs(*domains[:2])
    right = _pairs(*domains[2:])
    keep = [set() for _ in domains]
    for (a, b, c), options in left.items():
        rest = right.get((total[0] - a, total[1] - b, total[2] - c))
        if rest:
            for u, v in options:
                keep[0].add(u)
                keep[1].add(v)
            for u, v in rest:
                keep[2].add(u)
                keep[3].add(v)
    require(all(keep), "lost incumbent duration pattern")
    return keep


def bounds(s: workload.Schedule, team: list, released: set, pairs: list) -> list:
    """Every feasible assignment has a supported pattern for each physician."""
    if len(team) != 4 or any(s.attrs[i][0] not in LENGTHS for i in released):
        return []
    by_doctor = {p: [[], [], []] for p in team}
    for x, (i, p) in enumerate(pairs):
        by_doctor[p][LENGTHS.index(s.attrs[i][0])].append(x)
    totals = tuple(sum(s.attrs[i][0] == d for i in released) for d in LENGTHS)
    domains = [_patterns(s, p, released, by_doctor[p]) for p in team]
    rows = []
    for p, patterns in zip(team, _supported(domains, totals), strict=True):
        groups = by_doctor[p]
        for size in range(1, 4):
            for subset in combinations(range(3), size):
                ids = [x for k in subset for x in groups[k]]
                counts = [sum(pattern[k] for k in subset) for pattern in patterns]
                lo, hi = min(counts), max(counts)
                if lo or hi < len(ids):
                    rows.append((ids, [1] * len(ids), lo, hi))
    return rows
