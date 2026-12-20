"""Scarcity is a sampling preference. The full repair model still decides ownership."""

import unittest
from collections import Counter
from random import Random
from unittest.mock import patch

import trade_report
import trades
import workload


def fixture() -> workload.Schedule:
    """Job zero has several upgrades. Job one has exactly one open upgrade."""
    case = {
        "slots": [[48 * i + 7, 48 * i + 16, "A" if i < 4 else "B"] for i in range(12)],
        "sites": [["A", "B"] for _ in range(12)],
        "away": [[] for _ in range(12)],
        "preferred": [["B", 1], ["B", 0], ["A", 0], ["A", 0]] + [["B", 0]] * 8,
        "weekly": 3,
        "rest": 12,
    }
    case["away"][3] = [2]
    return workload.Schedule(case, list(range(12)), [[(0, 99)] * 4 for _ in range(12)])


class ScarcityTest(unittest.TestCase):
    """Check dynamic counts, matched sampling and compensation choices."""

    def test_rank_and_refresh(self) -> None:
        """A non-target transfer changes the available weekly capacity."""
        s = fixture()
        scores = trades.available_points(s)
        rng = Random(9)  # noqa: S311 - fixed sampling
        rare = trades.Scarcity(s, scores, policy="scarce")
        low = trades.Scarcity(s, scores, policy="open")
        self.assertEqual(low.target(rng)[0], 0)
        self.assertEqual(rare.target(rng), (1, 2, 1))
        self.assertEqual(rare.options[1], [2])
        s.move(3, 2)
        s.move(0, 2)
        self.assertIsNone(rare.target(rng))
        self.assertEqual(rare.options[1], [])
        s.move(0, 0)
        self.assertEqual(rare.target(rng), (1, 2, 1))

    def test_fixed_rest_and_site(self) -> None:
        """Reject a better-scoring physician blocked by time or site."""
        s = fixture()
        s.case["slots"][2] = [55, 64, "A"]
        s.case["away"][3] = []
        s.case["sites"][3] = ["B"]
        s.case["slots"][3][2] = "B"
        s = workload.Schedule(s.case, s.roster, s.bands)
        selector = trades.Scarcity(s, trades.available_points(s), policy="scarce")
        selector.target(Random(3))  # noqa: S311 - fixed sampling
        self.assertEqual(selector.options[1], [])

    def test_matched_return(self) -> None:
        """Reserve one matching shift without changing teams or random draws."""
        s = fixture()
        s.move(5, 2)
        scores = trades.available_points(s)
        a, b = Random(3), Random(3)  # noqa: S311 - paired streams
        scarce = trades.Scarcity(s, scores, policy="scarce")
        paired = trades.Scarcity(s, scores, policy="return")
        for _ in range(20):
            t, r, choice = scarce.select(a, 1)
            u, v, back = paired.select(b, 1)
            self.assertEqual(a.getstate(), b.getstate())
            self.assertEqual(t, u)
            self.assertEqual(choice, [1, 2, 1, None])
            self.assertEqual(back, [1, 2, 1, 5])
            self.assertIn(1, r)
            self.assertTrue({1, 5} <= v)
            self.assertLessEqual(len(v), 4)
            self.assertLessEqual(len(r - v), 1)

    def test_return_requires_equal_workload(self) -> None:
        """Skip the higher-scoring return when it changes the shift duration."""
        s = fixture()
        s.case["slots"][5][1] += 1
        s = workload.Schedule(s.case, s.roster, s.bands)
        s.move(5, 2)
        selector = trades.Scarcity(s, trades.available_points(s), policy="return")
        _, released, choice = selector.select(Random(3), 1)  # noqa: S311
        self.assertEqual(choice, [1, 2, 1, 2])
        self.assertTrue({1, 2} <= released)

    def test_target_audit(self) -> None:
        """Recount options and distinguish nominations from accepted exchanges."""
        s = fixture()
        s.move(5, 2)
        stats = Counter()
        event = {"target": [1, 2, 1, 5], "gain": 0, "changes": []}
        trade_report._record_target(s, {1, 5}, event, stats)
        event.update(gain=2, changes=[[1, 2], [5, 1]])
        trade_report._record_target(s, {1, 5}, event, stats)
        self.assertEqual(stats["returns"], 2)
        self.assertEqual(stats["transfers"], 1)
        self.assertEqual(stats["exchanges"], 1)
        self.assertEqual(stats["upgrades"], 2)
        event["target"][2] = 2
        with self.assertRaisesRegex(ValueError, "invalid scarcity target"):
            trade_report._record_target(s, {1, 5}, event, stats)

    def test_fallback(self) -> None:
        """An empty sample uses the standard partial release with no pins."""
        s = fixture()
        scores = trades.available_points(s)
        selector = trades.Scarcity(s, scores, policy="return")
        with (
            patch.object(selector, "target", return_value=None),
            patch("trades.select", return_value=([0, 1, 2, 3], {0, 1, 2, 3})) as base,
        ):
            rng = Random(1)  # noqa: S311 - fixed sampling
            _, _, target = selector.select(rng, 1)
            self.assertIsNone(target)
            base.assert_called_once_with(
                s, rng, 4, 1, targeted=True, scores=scores, partial=True
            )
