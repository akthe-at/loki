"""Regression checks for paired repair diagnostics and reversible guidance."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import runner
import trades
import workload
from repair_diagnostics import classify, reconcile
from test_trades import tiny


class RepairDiagnosticTest(unittest.TestCase):
    """Keep solution quality, hint validity and proofs independent."""

    def test_classification(self) -> None:
        """Never infer a missed improvement from a loose bound."""
        self.assertEqual(classify("optimal", 0, 0), "proved")
        self.assertEqual(classify("feasible", 1, 1), "proof_only")
        self.assertEqual(classify("feasible", 1, 2), "partial")
        self.assertEqual(classify("feasible", -1, 1), "missed")
        self.assertEqual(classify("unknown", None, 0), "proof_only")
        self.assertEqual(classify("unknown", None, None), "unresolved")

    def test_cross_check(self) -> None:
        """Separate conflicting evidence from incomplete evidence."""
        rows = [{"gain": 2, "bound": 5}, {"gain": None, "bound": None}]
        self.assertIsNone(reconcile(rows, 3))
        self.assertEqual(reconcile(rows, 2), 2)
        self.assertEqual(reconcile([*rows, {"gain": 1, "bound": 2}], 4), 2)
        with self.assertRaisesRegex(ValueError, "contradictory"):
            reconcile(rows, 1)

    @unittest.skipUnless(runner.BINARY.exists(), "build the roster adapter first")
    def test_infeasible_suggestion(self) -> None:
        """An infeasible root suggestion cannot replace the incumbent baseline."""
        team = list(range(4))
        bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        s = workload.Schedule(tiny(), team, bands)
        with TemporaryDirectory() as directory:
            root = Path(directory)
            with trades.batch(root, 1000, direct=False, guided=True, work=1) as worker:
                for adapter in (worker, None):
                    stats = {}
                    changes, status, gain = trades.repair(
                        s,
                        team,
                        set(team),
                        "loki",
                        root,
                        1000,
                        adapter,
                        suggestion=dict.fromkeys(team, 0),
                        telemetry=stats,
                    )
                    self.assertEqual((status, gain), ("optimal", 4))
                    self.assertEqual(dict(changes), {i: (i - 1) % 4 for i in team})
                    self.assertEqual(s.roster, team)
                    self.assertIn("work", stats)
                    self.assertIn("lp_ns", stats)
