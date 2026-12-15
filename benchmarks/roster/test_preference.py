"""Guard final-priority proof scope and the frozen evaluation inputs."""

import tempfile
import unittest
from pathlib import Path

import championship
import scorecard


class PreferenceTest(unittest.TestCase):
    """Check conditional certificates against all available witnesses."""

    def test_inputs(self) -> None:
        """Retain fresh draws and ordering copies with their ranked sidecars."""
        draws = championship.preference_population()
        old = (
            championship.population()
            | championship.blind_population()
            | championship.bounds_population()
            | championship.monthly_population()
        )
        seeds = {x[2] for x in draws.values()}
        self.assertEqual((len(draws), len(seeds)), (29, 22))
        self.assertTrue(seeds.isdisjoint(x[2] for x in old.values()))
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            self.assertEqual(len(championship.plan(root, "champ-pref-blind")), 116)
            championship.verify_lock(root, split="preference")
            (root / "mixed31-907.lex").write_text("0")
            with self.assertRaisesRegex(ValueError, "changed"):
                championship.verify_lock(root, split="preference")

    def test_bound(self) -> None:
        """A stronger checked witness invalidates a claimed lower bound."""
        a = {
            "id": "a",
            "name": "mixed",
            "witness_id": "a",
            "status": "feasible",
            "score": 9,
            "upper": 9,
            "vector": [-9, 2, -7],
            "proven_goals": 2,
            "final_bound": -11,
        }
        b = dict(a, id="b", name="mixed-twin", vector=[-9, 2, -10])
        scorecard.check_claims([a, b])
        for changes in ({"final_bound": -8}, {"proven_goals": 1}):
            with self.assertRaisesRegex(ValueError, "invalid final bound"):
                scorecard.check_claims([a | changes, b])
        with self.assertRaisesRegex(ValueError, "unmatched final proof"):
            scorecard.check_claims([dict(b, proven_goals=3, status="optimal")])

    def test_priority_history(self) -> None:
        """Reject a changed intermediate vector even if the final prefix agrees."""
        a = {
            "id": "a",
            "entry": "partition/adaptive",
            "name": "example",
            "block": 0,
            "mode": "solve",
            "seed": 1,
            "sha256": "hash",
            "work_limit": 1,
            "first_work": 0.1,
            "score": 3,
            "vector": [-3, 1, -6],
            "proven_goals": 2,
            "final_bound": -9,
        }
        b = dict(a, id="b", entry="branch/adaptive")
        events = [
            {"id": uid, "cost": -3, "vector": [-3, 2 - k, -4], "prefix": k}
            for uid in "ab"
            for k in (0, 1)
        ]
        scorecard.check_interventions([a, b], events)
        events[-1]["vector"][-1] = -3
        with self.assertRaisesRegex(ValueError, "earlier events"):
            scorecard.check_interventions([a, b], events)
