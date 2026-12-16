"""Regression tests for ED workload targets, moves and preference locks."""

import tempfile
import unittest
from pathlib import Path
from time import perf_counter

import ed
import opb
import workload
import workload_bench
import workload_report


class WorkloadTest(unittest.TestCase):
    """Check the model against the independent interval checker."""

    def test_bound(self) -> None:
        """Each preferred match needs both demand and available shift capacity."""
        case = {
            "slots": [[7, 16, "A"], [9, 18, "B"], [9, 18, "B"]],
            "preferred": [["B", 1], ["C", 0]],
        }
        self.assertEqual(workload_report.ceiling(case, [1, 2]), 5)
        self.assertEqual(workload_report.ceiling(case, [2, 1]), 8)

    def test_targets(self) -> None:
        """Handle exclusive sites, missing weekends and consecutive days off."""
        case = ed.generate(9301)
        case["away"][20] = [d for d in range(182) if d % 7 >= 5]
        case["away"][21] = list(range(0, 182, 2))
        case["away"][22] = []
        bands = workload.targets(case)
        self.assertEqual(bands[0][2], (0, 0))
        self.assertEqual(bands[20][3], (0, 0))
        self.assertEqual(bands[21][2], (0, 0))
        self.assertLess(bands[21][0][1], bands[22][0][0])
        for i, k in enumerate((12, 12, 9, 9, 9, 9, 9, 9, 9, 3)):
            lo, hi = bands[i][0]
            self.assertEqual((lo % k, hi % k), (0, 0))
            self.assertLessEqual(hi - lo, k)
        for k, total in enumerate((22386, 2548, 546, 728)):
            self.assertLessEqual(sum(b[k][0] for b in bands), total)
            self.assertGreaterEqual(sum(b[k][1] for b in bands), total)

    def test_fallback(self) -> None:
        """An unproven start can move within its excess budget only."""
        bands = [[(315, 318), (35, 36), (7, 8), (9, 10)]]
        self.assertEqual(
            workload.envelope([(312, 38, 8, 9)], bands),
            [[(312, 321), (33, 38), (7, 8), (9, 10)]],
        )

    def test_rows(self) -> None:
        """Reject either side of every interval, independently of score."""
        case = {"slots": [[5 * 24 + 23, 6 * 24 + 8, "Site C"]]}
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "mini.opb"
            for k, value in enumerate((9, 1, 1, 1)):
                band = [(0, 20)] * 4
                band[k] = (value, value)
                path.write_text("* #variable= 2 #constraint= 0\nmin: -1 x1 ;\n")
                workload_bench.lock(path, case, [(0, 0), (0, 0)], [band])
                problem = opb.read(path)
                opb.verify(problem, [1], -1)
                with self.assertRaises(ValueError):
                    opb.verify(problem, [], 0)
                with self.assertRaises(ValueError):
                    opb.verify(problem, [1, 2], -1)

    def test_fair_start(self) -> None:
        """Verify every phase and reject the old greedy start under the new rows."""
        case = ed.generate(9301)
        bands = workload.targets(case)
        stages = workload_bench.construct(case, "fair", perf_counter())
        scores = [workload.measure(case, s["roster"], bands) for s in stages]
        self.assertGreater(scores[0]["penalty"], scores[1]["penalty"])
        self.assertGreater(scores[1]["penalty"], 0)
        self.assertTrue(all(s["penalty"] == 0 for s in scores[2:]))
        points = [s["points"] for s in scores[2:]]
        self.assertEqual(points, sorted(points))
        self.assertGreater(points[-1], scores[0]["points"])
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "test.opb"
            index = ed._index(case, [])
            path.write_text(f"* #variable= {len(index)} #constraint= 0\nmin: -1 x1 ;\n")
            workload_bench.lock(path, case, list(index), bands)
            problem = opb.read(path)
            allowed = workload_bench.achieved(case, stages, bands)
            self.assertEqual(allowed, bands)
            assignments = list(index)
            with self.assertRaisesRegex(ValueError, "fairness lost"):
                workload_bench.check_witness(
                    case,
                    assignments,
                    [index[i, p] for i, p in enumerate(case["greedy"])],
                    -scores[0]["points"],
                    bands,
                    allowed,
                )
            for stage in stages[2:]:
                bits = [index[i, p] for i, p in enumerate(stage["roster"])]
                opb.verify(problem, bits, -int(1 in bits))
            greedy = [index[i, p] for i, p in enumerate(case["greedy"])]
            with self.assertRaisesRegex(ValueError, "OPB constraint"):
                opb.verify(problem, greedy, -int(1 in greedy))
