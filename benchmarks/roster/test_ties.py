"""Check equal-gain choice against the complete ED rules."""

import unittest
from copy import deepcopy
from itertools import permutations

import ties
import workload
from test_trades import tiny


def schedule() -> workload.Schedule:
    """Two doctors want shift zero. The shorter exchange fills two weeks."""
    case = tiny()
    case["slots"] = [
        [day * 24 + 7, day * 24 + 16, f"S{site}"]
        for day, site in [(0, 0), (2, 3), (7, 1), (14, 2), (16, 3), (21, 3)]
    ]
    case["weekly"] = 2
    case["preferred"] = [["S1", 0], ["S0", 0], ["S0", 0], ["S3", 0]]
    start = [0, 1, 1, 2, 2, 3]
    bands = [[(9 * n, 9 * n), (n, n), (0, 0), (0, 0)] for n in [1, 2, 2, 1]]
    return workload.Schedule(case, start, bands)


class TieTest(unittest.TestCase):
    """Check fixed assignments, alternative objectives and stable decisions."""

    def test_priorities(self) -> None:
        """Restoring one owner can consume both remaining weekly openings."""
        s = schedule()
        original = deepcopy(vars(s))
        short = [(0, 1), (2, 0)]
        long = [(0, 2), (2, 0), (3, 1)]
        for proposal in (short, long):
            for flexible, expected in ((False, short), (True, long)):
                changes, delta, full = ties.choose(
                    s, {0, 2, 3}, proposal, 2, flexible=flexible
                )
                self.assertEqual(changes, expected)
                self.assertEqual(delta, len(expected) - len(proposal))
                self.assertEqual(full, -2 * delta)
        self.assertEqual(vars(s), original)

    def test_enumerated_neighbors(self) -> None:
        """Independently check all neutral swaps, including leave and fixed rest."""
        for restriction in ("none", "leave", "rest", "duration", "site"):
            s = schedule()
            case = s.case
            if restriction == "leave":
                case["away"][2] = [0]
            elif restriction == "rest":
                case["slots"][4] = [14 * 24 + 16, 14 * 24 + 25, "S3"]
                # Keep the original shift at day 14 legal for doctor two.
                s.roster[4] = 1
                s.roster[1] = 2
                case["nights"] = 1
            elif restriction == "duration":
                case["slots"][3][1] -= 3
            elif restriction == "site":
                case["sites"][2].remove("S0")
            released = {0, 2, 3}
            s = workload.Schedule(case, s.roster, s.bands)
            s.bands = [[(v, v) for v in load] for load in s.loads]
            options = optima(s, released)
            self.assertTrue(options)
            for roster in options:
                changes = [
                    (i, roster[i]) for i in sorted(released) if roster[i] != s.roster[i]
                ]
                # Every pair of optimal permutations here differs by one swap.
                for flexible in (False, True):
                    selected, _, _ = ties.choose(
                        s, released, changes, 2, flexible=flexible
                    )
                    result = s.roster.copy()
                    for i, p in selected:
                        result[i] = p
                    self.assertIn(result, options)
                    ranks = [rank(s, option, flexible=flexible) for option in options]
                    self.assertEqual(rank(s, result, flexible=flexible), min(ranks))


def optima(s: workload.Schedule, released: set[int]) -> list:
    """Enumerate every legal assignment at the two-point upper bound."""
    target = workload.measure(s.case, s.roster, s.bands)["points"] + 2
    result = []
    for owners in permutations(range(3)):
        roster = s.roster.copy()
        for i, p in zip(sorted(released), owners, strict=True):
            roster[i] = p
        try:
            score = workload.measure(s.case, roster, s.bands)
        except ValueError:
            continue
        if score["points"] == target and not score["penalty"]:
            result.append(roster)
    return result


def rank(s: workload.Schedule, roster: list, *, flexible: bool) -> tuple:
    """Count changes and weeks at the limit without incremental state."""
    schedule_after = workload.Schedule(s.case, roster, s.bands)
    full = sum(
        n == s.case["weekly"]
        for counts in schedule_after.weeks
        for n in counts.values()
    )
    changes = sum(p != q for p, q in zip(roster, s.roster, strict=True))
    return (full if flexible else 0, changes)
