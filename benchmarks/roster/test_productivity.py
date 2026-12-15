"""Check the v2 lock and guard the intervention boundary."""

import json
import tempfile
import unittest
from pathlib import Path

import championship
import runner
import scorecard


class ProductivityTest(unittest.TestCase):
    """Exercise measurement invariants without inspecting blind performance."""

    def test_lock(self) -> None:
        """Ordering twins share data but permute assignment IDs and rows."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            lock = championship.freeze(root, blind=True)
            self.assertEqual(lock, championship.BLIND_LOCK.read_text())
            championship.verify_lock(root, split="blind")
            for name in ("mixed31-607", "weighted-607"):
                base = json.loads((root / f"{name}.json").read_text())
                twin = json.loads((root / f"{name}-twin.json").read_text())
                self.assertNotEqual(base["assignments"], twin["assignments"])
                self.assertEqual(
                    sorted(base["assignments"]), sorted(twin["assignments"])
                )
                twin["case"].pop("permutation")
                self.assertEqual(base["case"], twin["case"])
            (root / "mixed31-607-twin.lex").write_text("1")
            with self.assertRaisesRegex(ValueError, "changed"):
                championship.verify_lock(root, split="blind")
        old = {x[2] for x in championship.population().values()}
        draws = championship.blind_population()
        self.assertTrue(old.isdisjoint({x[2] for x in draws.values()}))
        self.assertEqual(len(draws), 20)

    def test_intervention(self) -> None:
        """An extra setup charge or different prior branch must fail replay."""
        first = {"kind": "Random_Variables", "goal": 0, "result": "Sat", "work": 0.001}
        last = dict(first, goal=2, start_work=1.1, trace=45, result="Unknown")
        base = {
            "config": "last",
            "id": "a",
            "sha256": "same",
            "strategy": "guided-full",
            "profile": "default",
            "seed": 1,
            "block": 0,
            "work_limit": 2,
            "first_work": 0.1,
            "score": 34,
            "vector": [-34, 2, -12],
            "proven_goals": 2,
            "rounds": [first, last],
        }
        candidate = dict(base, config="reset", id="b", vector=[-34, 2, -20])
        events = [{"id": i, "cost": -30, "vector": [-30, 5, 9]} for i in "ab"]
        scorecard.check_interventions([base, candidate], events)
        for change in ({"start_work": 1.100000007}, {"trace": 46}):
            altered = dict(candidate, rounds=[first, last | change])
            with self.assertRaisesRegex(ValueError, "premature"):
                scorecard.check_interventions([base, altered], events)
        premature = dict(
            candidate, config="halve", rounds=[first, dict(last, work=0.002)]
        )
        with self.assertRaisesRegex(ValueError, "premature"):
            scorecard.check_interventions([base, premature], events)
        earlier = {"id": "a", "cost": -31, "prefix": 1, "vector": [-31, 2, 7]}
        with self.assertRaisesRegex(ValueError, "earlier incumbent history"):
            scorecard.check_interventions([base, candidate], [*events, earlier])
        events[1]["vector"][2] = 8
        with self.assertRaisesRegex(ValueError, "initial vector"):
            scorecard.check_interventions([base, candidate], events)

    def test_main_gains(self) -> None:
        """Discard incidental changes to rewards while improving coverage."""
        log = [
            {"cost": -1, "vector": [-1, 2, -10], "prefix": 0},
            {"cost": -2, "vector": [-2, 3, -3], "prefix": 0},
            {"cost": -2, "vector": [-2, 1, -4], "prefix": 1},
            {"cost": -2, "vector": [-2, 1, -7], "prefix": 2},
        ]
        row = {
            "id": "a",
            "score": 2,
            "vector": log[-1]["vector"],
            "rounds": [{"goal": 1, "result": "Sat", "gain": 2}],
        }
        scorecard._main_gains(row, log)
        self.assertEqual(row["main_improvements"], [1, 0, 1])
        self.assertEqual(row["main_gain"], [1, 0, 3])

    def test_telemetry(self) -> None:
        """Release and post-propagation counts cannot exceed their parent sets."""
        r = {"released": 3, "work": 0.02}
        details = {"rounds": [r]}
        runner._telemetry(
            details, "effort", "8 4 4 1 0.001 0.01 0.25 1 3 1 4 2 6".split()
        )
        with self.assertRaisesRegex(ValueError, "open domains"):
            runner._telemetry(details, "domains", "2 2 1 1 5 3 1 4 5 1 6".split())
