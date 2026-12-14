"""Exercise the independent checker with both legal and corrupted records."""

import json
import tempfile
import unittest
from pathlib import Path

import cases
import championship
import runner
import scorecard


class ChampionshipTest(unittest.TestCase):
    """Protect experiment identities and interpretation of solver answers."""

    def test_freeze(self) -> None:
        """Recreate all inputs without running either solver."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            lock = championship.freeze(root)
            self.assertEqual(lock, championship.LOCK.read_text())
            championship.verify_lock(root)
            (root / "tiny.lex").write_text("0")
            with self.assertRaisesRegex(ValueError, "changed"):
                championship.verify_lock(root)
        seeds = list(map(set, championship.SEEDS.values()))
        self.assertEqual(sum(map(len, seeds)), len(set.union(*seeds)))
        self.assertEqual(len(set(lock.split()[::2])), len(championship.population()))

    def test_ordering(self) -> None:
        """Reindex the shuffled OPB and compare every coefficient and row."""

        def normalized(kind: str) -> tuple:
            data = championship.generate(kind, 30700)
            text, ids = cases.encode(data)
            rows = [
                tuple(
                    ids[int(w[1:]) - 1] if w.startswith("x") else w
                    for w in line.split()
                )
                for line in text.splitlines()[1:]
            ]
            return ids, sorted(rows, key=str)

        original, rows = normalized("balanced")
        shuffled, equivalent = normalized("permuted")
        self.assertNotEqual(original, shuffled)
        self.assertEqual(rows, equivalent)

    def test_sequence_and_load(self) -> None:
        """Reject a third night and a forged minimum, lock and weighted reward."""
        data = cases.generate("nights", 0, 3)
        data["night_limit"] = 2
        roster = {s: "B" if s.endswith("N") else None for s in data["slots"]}
        with self.assertRaisesRegex(ValueError, "night sequence"):
            cases.check(data, roster, 3)
        roster["2.0.N"] = None
        cases.check(data, roster, 2)
        with self.assertRaisesRegex(ValueError, "minimum"):
            cases.check(dict(data, minimum={"A": 1}), roster, 2)
        with self.assertRaisesRegex(ValueError, "lock"):
            cases.check(dict(data, locks={"2.0.N": "B"}), roster, 2)
        data.update(weighted=True, points={s: {"B": -7} for s in roster})
        cases.check(data, roster, -14)
        with self.assertRaisesRegex(ValueError, "claimed"):
            cases.check(data, roster, 14)

    def test_ranked_replay(self) -> None:
        """Verify a tiny optimum and reject corrupted witnesses and proof scope."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            data = championship.generate("tiny", 0)
            self.assertEqual(min(championship.enumerate_tiny(data)), [-3, 0, 0])
            cases.make_input(root, "tiny", data)
            job = {
                "name": "tiny",
                "id": "0000",
                "mode": "solve",
                "strategy": "matched",
                "split": "control",
                "arm": "cpsat",
                "config": "portfolio",
            }
            problem = runner.opb.read(root / "tiny.opb")
            good = (
                "event 1 -3 0 0 0\nprefix 3\nbits 1 5 8\n"
                "result optimal -3 -3 1 2 1 1 0 0 - - - -\n"
            )
            raw = root / "0000.txt"
            raw.write_text(good)
            runner.reconcile(root, job, problem, replay=False)
            runner.reconcile(root, job, problem, replay=True)
            for forged in ("bits 1 4 7", "bits 1 2 5 8", "bits 1 5 9"):
                raw.write_text(good.replace("bits 1 5 8", forged))
                with self.assertRaises(ValueError):
                    runner.reconcile(root, job, problem, replay=True)
            for old, new in [
                ("prefix 3", "prefix 2"),
                ("optimal -3 -3", "optimal -3 -2"),
                ("event 1 -3 0", "event 1 -3 1"),
                ("optimal", "unknown"),
            ]:
                raw.write_text(good.replace(old, new))
                with self.assertRaises(ValueError):
                    runner.reconcile(root, job, problem, replay=True)
            raw.write_text(good)
            path = root / "0000.json"
            witness = json.loads(path.read_text())
            witness["report"]["weekends"]["A"] = 2
            cases.save(path, witness)
            with self.assertRaisesRegex(ValueError, "saved witness"):
                runner.reconcile(root, job, problem, replay=True)

    def test_no_incumbent(self) -> None:
        """A deadline cannot certify even an independently impossible case."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            data = championship.generate("locks", 0)
            cases.make_input(root, "locks", data)
            job = {
                "name": "locks",
                "id": "0000",
                "mode": "solve",
                "strategy": "matched",
                "split": "control",
                "arm": "cpsat",
                "config": "portfolio",
            }
            (root / "0000.txt").write_text("result unknown 0 0 1 1 1 0 0 0 - - - -")
            stats, _ = runner.reconcile(
                root, job, runner.opb.read(root / "locks.opb"), replay=False
            )
            self.assertEqual(stats["cause"], "limit")
            self.assertIsNone(stats["proof_ms"])
            self.assertIsNone(stats["score"])

    def test_contradiction(self) -> None:
        """Check across arms, including negative scores and equivalent orders."""
        base = {
            "id": "1",
            "name": "permuted-307",
            "witness_id": "1",
            "status": "feasible",
            "score": -4,
            "upper": -1,
        }
        other = dict(base, name="balanced-307", score=0, upper=1)
        with self.assertRaisesRegex(ValueError, "bound"):
            scorecard.annotate([base, other], [])
        with self.assertRaisesRegex(ValueError, "contradiction"):
            scorecard.annotate(
                [base, dict(other, status="infeasible", witness_id=None)], []
            )
