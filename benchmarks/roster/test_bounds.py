"""Guard the fresh objective-bound population and the measurement protocol."""

import tempfile
import unittest
from pathlib import Path

import championship
import scorecard


class BoundsTest(unittest.TestCase):
    """Check holdout identity without measuring holdout performance."""

    def test_frozen_inputs(self) -> None:
        """Both historical populations remain separate from v3."""
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(
                championship.freeze_bounds(Path(directory)),
                championship.BOUNDS_LOCK.read_text(),
            )
            championship.verify_lock(Path(directory), split="bounds")
            (Path(directory) / "mixed31-701-twin.lex").write_text("0")
            with self.assertRaisesRegex(ValueError, "changed"):
                championship.verify_lock(Path(directory), split="bounds")
        old = championship.population() | championship.blind_population()
        draws = championship.bounds_population()
        self.assertEqual(len(draws), 24)
        seeds = {x[2] for x in draws.values()}
        self.assertEqual(len(seeds), 20)
        self.assertTrue(seeds.isdisjoint(x[2] for x in old.values()))

    def test_stops(self) -> None:
        """Reject incomplete pairs, changed starts and lost certificates."""
        first = {
            "config": "adaptive",
            "entry": "guided/adaptive",
            "name": "weighted",
            "work_limit": 0.8,
            "seed": 1,
            "mode": "first",
            "sha256": "fixed",
            "first_work": 0.01,
            "first_score": 3,
            "score": 3,
            "upper": 6,
        }
        full = dict(first, mode="solve", upper=5, score=4)
        scorecard._check_bound_stops([first, full])
        with self.assertRaisesRegex(ValueError, "changed first vector"):
            scorecard.check_interventions(
                [dict(first, id="a"), dict(full, id="b")],
                [
                    {"id": "a", "cost": -3, "vector": [-3, 2]},
                    {"id": "b", "cost": -3, "vector": [-3, 1]},
                ],
            )
        for change in ({"first_work": 0.02}, {"first_score": 2}, {"upper": 7}):
            with self.assertRaises(ValueError):
                scorecard._check_bound_stops([first, full | change])
        with self.assertRaises(ValueError):
            scorecard._check_bound_stops([first])
