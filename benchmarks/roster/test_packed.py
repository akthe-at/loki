"""Check preference preservation, tie proofs and replay of restorations."""

import unittest
from pathlib import Path
from random import Random
from unittest.mock import patch

import packed_tree
import trades
import workload
from test_projection import schedule, solutions
from test_trades import tiny
from trade_bench import POLISH, _check_tie, check_bounds, restoration_release


class ReplayTest(unittest.TestCase):
    """Only equal-score restorations can enter the final pass."""

    def test_release(self) -> None:
        """A release contains only shifts already reassigned since the start."""
        original = [0, 1, 2, 3]
        s = workload.Schedule(
            tiny(), [1, 0, 2, 3], [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        )
        team, release = restoration_release(s, original, {0, 1}, Random(1), 8)  # noqa: S311
        self.assertEqual(set(team), set(original))
        self.assertEqual(release, {0, 1})

    def test_invalid_restoration(self) -> None:
        """Reject neutral edits that restore no owners and undocumented timeouts."""
        e = {
            "status": "polish",
            "gain": 0,
            "ub": None,
            "tie_status": "optimal",
            "tie_after": 0,
            "changes": [(0, 2)],
        }
        args = ({}, [], POLISH, [1, 0, 2, 3], [0, 1, 2, 3], 0)
        with self.assertRaisesRegex(ValueError, "restoration drift"):
            _check_tie(*args, e)
        with self.assertRaisesRegex(ValueError, "unproved tie"):
            _check_tie(
                *args, dict(e, tie_status="timeout", changes=[(0, 0)], tie_after=1)
            )
        with self.assertRaisesRegex(ValueError, "invalid restoration"):
            check_bounds(POLISH, dict(e, gain=-1))


@unittest.skipUnless(packed_tree.LIBRARY.exists(), "build the packed adapter first")
class PackedTest(unittest.TestCase):
    """The direct adapter and two objectives must agree with enumeration."""

    def test_signed(self) -> None:
        """Alternate model sizes and include empty and infeasible rows."""
        rng = Random(9921)  # noqa: S311 - deterministic
        for _ in range(200):
            n = rng.randint(1, 8)
            ids = list(range(n))
            rows = []
            weights = [rng.randint(-3, 3) for _ in ids]
            for _ in range(rng.randint(0, 7)):
                xs = rng.sample(ids, rng.randint(0, n))
                coeff = [rng.randint(-4, 4) for _ in xs]
                a, b = sorted([rng.randint(-4, 4), rng.randint(-4, 4)])
                rows.append((xs, coeff, a, b))
            expected = solutions((ids, weights, [], rows))
            status, bits, value, bound = packed_tree.solve(
                weights, ids[::2], rows, 10**9, {}
            )
            if expected:
                self.assertEqual(
                    (status, value, bound),
                    ("optimal", max(expected.values()), expected[tuple(bits)]),
                )
            else:
                self.assertEqual(status, "infeasible")

    def test_ties(self) -> None:
        """Check exact lexicographic preference and distance, including complements."""
        s = schedule()
        team = list(range(4))
        pairs, _, hints, rows = trades.model(s, team, set(team))
        rng = Random(931)  # noqa: S311 - deterministic
        proved = 0
        for _ in range(60):
            weights = [rng.randrange(3) for _ in pairs]
            problem = pairs, weights, hints, rows
            stats = {}
            status, bits, value, bound = packed_tree.repair(problem, 1000, team, stats)
            opt = max(
                (v, len(set(xs) & set(hints))) for xs, v in solutions(problem).items()
            )
            self.assertEqual((status, value), ("optimal", bound))
            self.assertEqual((value, len(set(bits) & set(hints))), opt)
            proved += stats.get("tie_status") == "optimal"
        self.assertGreater(proved, 0)

    def test_timeout(self) -> None:
        """A secondary timeout cannot erase the primary proof or replace its roster."""
        team = list(range(4))
        bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        s = workload.Schedule(tiny(), team, bands)
        stats = {}
        with patch("packed_tree.perf_counter_ns", side_effect=[0, 10**10]):
            changes, status, gain = trades.repair(
                s,
                team,
                set(team),
                "packed-counts",
                Path(),
                1000,
                reference=s.roster,
                telemetry=stats,
            )
        self.assertEqual((status, gain), ("optimal", 4))
        self.assertEqual(stats["tie_status"], "timeout")
        self.assertEqual(changes, stats["primary"])

    def test_equal_score(self) -> None:
        """Fully undo a neutral reassignment, never undo a preference increase."""
        start = list(range(4))
        case = tiny()
        case["preferred"] = [["S1", 0]] * 4
        s = workload.Schedule(
            case, [1, 0, 3, 2], [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        )
        problem = trades.model(s, start, set(start))
        stats = {}
        changes = packed_tree.restore(problem, start, 1000, stats)
        self.assertEqual(dict(changes), dict(enumerate(start)))
        self.assertEqual(stats["tie_after"], 4)
        s = workload.Schedule(tiny(), [3, 0, 1, 2], s.bands)
        problem = trades.model(s, start, set(start))
        self.assertFalse(packed_tree.restore(problem, start, 1000, {}))
