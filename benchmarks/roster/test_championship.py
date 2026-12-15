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

    def test_adaptation(self) -> None:
        """Compare policies under the same first-solution strategy and budget."""
        with tempfile.TemporaryDirectory() as directory:
            jobs = championship.plan(Path(directory), "champ-adapt-wall")
            self.assertEqual(len(jobs), 64)
            for i in range(0, len(jobs), 4):
                group = jobs[i : i + 4]
                self.assertEqual(len({j["sha256"] for j in group}), 1)
                self.assertEqual(len({j["strategy"] for j in group}), 1)
                self.assertEqual([j["seed"] for j in group], [1, 1, 2, 2])
                self.assertEqual(
                    [j["config"] for j in group],
                    ["portfolio", "keep-repeat", "keep-repeat", "portfolio"],
                )

    def test_feedback_start(self) -> None:
        """Detect a cutoff change before either option can affect search."""
        a = {"result": "Unknown", "setup_ns": 17, "work": 0.05}
        b = {"result": "Sat", "setup_ns": 9, "work": 0.01}
        baseline = scorecard._before_feedback({"rounds": [a, b]})
        same = {"rounds": [dict(a, setup_ns=19), dict(b, work=0.010000007), a]}
        self.assertEqual(baseline, scorecard._before_feedback(same))
        same["rounds"][0]["work"] += 0.000000007
        self.assertNotEqual(baseline, scorecard._before_feedback(same))

    def test_last_priority(self) -> None:
        """Reject differences after a successful round on an earlier goal."""
        a = {"goal": 0, "result": "Sat", "setup_ns": 17, "work": 0.05}
        b = {"goal": 2, "result": "Sat", "setup_ns": 9, "work": 0.01}
        base = {
            "config": "portfolio",
            "name": "example",
            "seed": 1,
            "block": 0,
            "work_limit": 1,
            "score": 42,
            "vector": [-42, 1, -200],
            "proven_goals": 2,
            "rounds": [a, b],
        }
        last = dict(base, config="last", rounds=[a, b, b], vector=[-42, 1, -202])
        scorecard._check_priority_scope([base, last])
        with self.assertRaisesRegex(ValueError, "premature"):
            changed = dict(last, rounds=[dict(a, work=0.050000007), b])
            scorecard._check_priority_scope([base, changed])
        with self.assertRaisesRegex(ValueError, "earlier priorities"):
            scorecard._check_priority_scope([base, dict(last, vector=[-41, 1, -202])])

    def test_last_plan(self) -> None:
        """Keep paired budgets, guidance, input order and search seeds aligned."""
        with tempfile.TemporaryDirectory() as directory:
            jobs = championship.plan(Path(directory), "champ-adapt-last-wall")
        self.assertEqual(len(jobs), 96)
        for i in range(0, len(jobs), 6):
            runs = jobs[i : i + 6]
            self.assertEqual(len({r["sha256"] for r in runs}), 1)
            self.assertEqual(len({r["strategy"] for r in runs}), 1)
            self.assertEqual([r["seed"] for r in runs], [1, 1, 1, 2, 2, 2])
            configs = [r["config"] for r in runs]
            self.assertEqual(set(configs[:3]), {"portfolio", "keep-repeat", "last"})
            self.assertEqual(configs[:3], configs[:2:-1])

    def test_round_gains(self) -> None:
        """A reported gain must match a transition on the active priority."""
        events = [
            {"cost": -7, "vector": [-7, 2, -5], "prefix": 0},
            {"cost": -7, "vector": [-7, 1, -2], "prefix": 1},
            {"cost": -7, "vector": [-7, 1, -8], "prefix": 2},
        ]
        row = {"goal": 2, "result": "Sat", "gain": 6}
        runner._check_gains([row], events)
        for bad in ([dict(row, goal=1)], [dict(row, gain=7)], [row, row]):
            with self.assertRaisesRegex(ValueError, "gain"):
                runner._check_gains(bad, events)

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
