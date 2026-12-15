"""Verify the monthly holdout and first-priority intervention."""

import tempfile
import unittest
from pathlib import Path

import championship
import scorecard


class MonthlyTest(unittest.TestCase):
    """Guard the new population and its pairings."""

    def test_population(self) -> None:
        """Keep 12 new months separate from all previous populations."""
        old = (
            championship.population()
            | championship.blind_population()
            | championship.bounds_population()
        )
        draws = championship.monthly_population()
        seeds = [seed for _, kind, seed in draws.values() if kind.startswith("mixed")]
        self.assertEqual((len(seeds), len(set(seeds))), (16, 12))
        self.assertTrue(set(seeds).isdisjoint(x[2] for x in old.values()))
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            jobs = championship.plan(root, "champ-month-blind")
            self.assertEqual(len(jobs), 4 * len(draws))
            championship.verify_lock(root, split="monthly")
            (root / "mixed28-811-twin.lex").write_text("0")
            with self.assertRaisesRegex(ValueError, "changed"):
                championship.verify_lock(root, split="monthly")

    def test_partition_start(self) -> None:
        """Reject an early work charge or a changed secondary cost."""
        a = {
            "id": "a",
            "block": 0,
            "name": "example",
            "entry": "bounds/adaptive",
            "mode": "solve",
            "seed": 1,
            "sha256": "hash",
            "work_limit": 1,
            "first_work": 0.2,
            "vector": [-2, 1],
        }
        b = dict(a, id="b", entry="partition/adaptive", vector=[-3, 1])
        events = [{"id": i, "cost": -2, "vector": [-2, 1]} for i in "ab"]
        scorecard.check_interventions([a, b], events)
        with self.assertRaisesRegex(ValueError, "different start"):
            scorecard.check_interventions([a, dict(b, first_work=0.21)], events)
        events[1]["vector"][1] = 2
        with self.assertRaisesRegex(ValueError, "first incumbent"):
            scorecard.check_interventions([a, b], events)
