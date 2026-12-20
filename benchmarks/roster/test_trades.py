"""Independent checks for fixed-complement preference repairs."""

import tempfile
import unittest
from itertools import product
from pathlib import Path

import ed
import runner
import trades
import workload
from trade_bench import verify


def tiny() -> dict:
    """Four fixed days with one physician per job and enough rest to rotate."""
    return {
        "slots": [[24 * d + 7, 24 * d + 16, f"S{d}"] for d in range(4)],
        "sites": [[f"S{d}" for d in range(4)] for _ in range(4)],
        "away": [[] for _ in range(4)],
        "preferred": [[f"S{(p + 1) % 4}", 0] for p in range(4)],
        "weekly": 3,
        "rest": 12,
        "hours": [9, 18],
        "capacity": 2,
        "nights": 1,
        "weekend": 1,
        "optimize": False,
    }


class TradeTest(unittest.TestCase):
    """Verify rotation direction, eligibility and residual bounds."""

    def test_rotations(self) -> None:
        """A directed cycle must give each shift to its predecessor."""
        case = tiny()
        bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        for depth in (4, 3):
            case["preferred"][depth - 1][0] = "S0"
            s = workload.Schedule(case, list(range(4)), bands)
            changes = trades.cycles(s, list(range(depth)), depth)
            self.assertEqual(dict(changes), {i: (i - 1) % depth for i in range(depth)})
            for i, p in changes:
                s.move(i, p)
            self.assertEqual(workload.measure(case, s.roster, bands)["penalty"], 0)
        case["away"][0] = [1]
        s = workload.Schedule(case, list(range(4)), bands)
        self.assertNotIn(1, trades._graph(s, [0, 1])[0])

    def test_projection(self) -> None:
        """Enumerate every completion and compare the projected rows to ED checks."""
        case = tiny()
        case["slots"] = [
            [7, 16, "S0"],
            [16, 25, "S1"],
            [36, 45, "S2"],
            [54, 63, "S3"],
            [126, 135, "S1"],
            [150, 159, "S2"],
        ]
        case["hours"] = [9, 27]
        case["capacity"] = 3
        case["weekly"] = 2
        case["away"][2] = [0]
        bands = [[(9, 27), (1, 3), (0, 1), (0, 1)]] * 3
        start = [0, 1, 0, 2, 1, 2]
        # Fourth physician has no shift here, so remove that physician.
        for key in ("away", "sites", "preferred"):
            case[key].pop()
        bands[1] = [(18, 18), (2, 2), (0, 1), (1, 1)]
        s = workload.Schedule(case, start, bands)
        released = {1, 2, 4, 5}
        pairs, _, hints, rows = trades.model(s, [0, 1, 2], released)
        self.assertEqual(
            [pairs[x] for x in hints], [(i, start[i]) for i in sorted(released)]
        )
        feasible = 0
        for assignment in product(range(3), repeat=4):
            roster = start.copy()
            for i, p in zip(sorted(released), assignment, strict=True):
                roster[i] = p
            try:
                valid = workload.measure(case, roster, bands)["penalty"] == 0
            except ValueError:
                valid = False
            chosen = {x for x, (i, p) in enumerate(pairs) if roster[i] == p}
            encoded = all(
                lo
                <= sum(w for x, w in zip(ids, weights, strict=True) if x in chosen)
                <= hi
                for ids, weights, lo, hi in rows
            )
            self.assertEqual(encoded, valid, assignment)
            feasible += valid
        self.assertGreater(feasible, 1)
        self.assertLess(feasible, 81)

    @unittest.skipUnless(runner.BINARY.exists(), "build the roster adapter first")
    def test_batch(self) -> None:
        """Repeat a request after a smaller one without leaking constraints."""
        bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        s = workload.Schedule(tiny(), list(range(4)), bands)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with trades.batch(root, 1000, direct=False) as worker:
                for n in (4, 2, 4):
                    team = list(range(n))
                    changes, status, ub = trades.repair(
                        s, team, set(team), "loki", root, 1000, worker
                    )
                    self.assertEqual(status, "optimal")
                    self.assertEqual(ub, 4 if n == 4 else 1)
                    roster = s.roster.copy()
                    for i, p in changes:
                        roster[i] = p
                    score = workload.measure(s.case, roster, bands)
                    self.assertEqual(score["penalty"], 0)
                    self.assertEqual(score["points"], 8 + ub)

    def test_replay(self) -> None:
        """Changed and late witnesses must pass the original checks."""
        from workload_bench import construct

        case = ed.generate(9301)
        start = construct(case, "repair", 0)[-1]["roster"]
        event = {"t": 7, "status": "pass", "gain": 0, "changes": [(0, 999)]}
        with self.assertRaisesRegex(ValueError, "invalid physician"):
            verify(case, start, "neutral", [event], 6)

    def test_skip(self) -> None:
        """A zero certificate bypasses model construction on every backend."""
        from random import Random
        from unittest.mock import patch

        from trade_bench import RECOVER, SCREENED, check_bounds, step

        s = workload.Schedule(
            tiny(), list(range(4)), [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        )
        rng = Random(1)  # noqa: S311 - fixed selection
        for arm in set(SCREENED) - set(RECOVER):
            with (
                patch("trades.select", return_value=([0, 1], {1})),
                patch("screening.priced", return_value=0) as bound,
                patch("trades.repair", return_value=([], "unknown", None)) as solve,
            ):
                event = {}
                args = (s, arm, rng, Path(), 2, 1, 12, None, event)
                self.assertEqual(step(*args), ([], "screened", 0))
                solve.assert_not_called()
                event.update(status="screened", gain=0, ub=0, changes=[])
                check_bounds(arm, event)
                with self.assertRaisesRegex(ValueError, "unsafe skip"):
                    check_bounds(arm, dict(event, screen_ub=1))
                bound.return_value = 1
                self.assertEqual(step(*args), ([], "unknown", None))
                solve.assert_called_once_with(
                    s, [0, 1], {1}, arm.split("-", 1)[0], Path(), 12, None
                )

    def test_cached_ranking(self) -> None:
        """Release membership and the random stream survive ownership changes."""
        from random import Random

        case = ed.generate(9301)
        s = workload.Schedule(case, case["greedy"], workload.targets(case))
        scores = trades.available_points(s)
        for i, row in enumerate(scores):
            self.assertEqual(
                {p for p, value in enumerate(row) if value >= 0}, s.eligible[i]
            )
        baseline = Random(1)  # noqa: S311 - deterministic reference
        ranked = Random(1)  # noqa: S311 - identical stream
        changed = ed.exchange(case)
        self.assertNotEqual(changed, s.roster)
        for roster in (case["greedy"], changed):
            for i, p in enumerate(roster):
                if p != s.roster[i]:
                    s.move(i, p)
            for count in range(1, 9):
                for _ in range(12):
                    self.assertEqual(
                        trades.select(s, baseline, 4, count, targeted=True),
                        trades.select(
                            s, ranked, 4, count, targeted=True, scores=scores
                        ),
                    )
                self.assertEqual(baseline.getstate(), ranked.getstate())

    def test_partial_sampling(self) -> None:
        """A cutoff tie can select either job. All unselected jobs remain eligible."""
        from random import Random

        # Owner 2 scores zero except on job 5. The only eligible alternative
        # for job 5 scores three, so its gain is zero.
        team = [0, 1, 2, 3]
        scores = [[v, -1, 0, 0] for v in (3, 2, 2, 1, 0)] + [[3, -1, 3, -1]]
        jobs = list(range(len(scores)))
        rng = Random(5)  # noqa: S311 - fixed sample of both tie outcomes
        outcomes = set()
        for _ in range(200):
            selected = trades._ranked(
                jobs.copy(), 2, team, scores, rng, 4, partial=True
            )
            self.assertEqual(len(set(selected)), 4)
            self.assertEqual(selected[0], 0)
            self.assertIn(selected[1], (1, 2))
            outcomes.add(frozenset(selected))
        self.assertEqual(len(outcomes), 9)
        for count in (1, 3, 6, 8):
            selected = trades._ranked(
                jobs.copy(), 2, team, scores, rng, count, partial=True
            )
            self.assertEqual(len(set(selected)), min(count, len(jobs)))
