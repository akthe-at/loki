"""Check the integer tree and redundant duration rows against enumeration."""

import unittest
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import durations
import runner
import trades
import workload
from test_projection import solutions
from test_trades import tiny


class DurationTest(unittest.TestCase):
    """A feasible roster must survive all duration cuts, including with fixed jobs."""

    def test_all_assignments(self) -> None:
        """Enumerate completions independently, including every ED shift length."""
        case = tiny()
        lengths = [6, 9, 12, 9, 12, 6, 9, 9]
        case.update(
            slots=[
                [24 * i + 7, 24 * i + 7 + d, f"S{i % 4}"] for i, d in enumerate(lengths)
            ],
            hours=[12, 24],
            capacity=3,
            weekend=2,
        )
        team = [3, 1, 0, 2]
        bands = [[(12, 24), (1, 3), (0, 1), (0, 2)]] * 4
        bands[2] = [(21, 21), (2, 2), (0, 0), (1, 1)]
        start = list(range(4)) * 2
        s = workload.Schedule(case, start, bands)
        release = {0, 1, 2, 3, 4, 5}
        pairs = trades.model(s, team, release)[0]
        rows = durations.bounds(s, team, release, pairs)
        self.assertTrue(rows)
        feasible = 0
        for owners in product(team, repeat=len(release)):
            roster = [*owners, *start[6:]]
            try:
                score = workload.measure(case, roster, bands)
            except ValueError:
                continue
            if score["penalty"]:
                continue
            feasible += 1
            for ids, _, lo, hi in rows:
                value = sum(roster[pairs[x][0]] == pairs[x][1] for x in ids)
                self.assertTrue(lo <= value <= hi)
        self.assertGreater(feasible, 1)

    def test_joint_support(self) -> None:
        """A locally possible count can consume too many of the short jobs."""
        domains = [{(1, 0, 0), (0, 1, 0)}, {(1, 0, 0)}, {(0, 0, 1)}, {(0, 0, 1)}]
        keep = durations._supported(domains, (1, 1, 2))
        self.assertEqual(keep[0], {(0, 1, 0)})


@unittest.skipUnless(
    runner.BINARY.with_name("roster-tree").exists(), "build the opt-in tree adapter"
)
class TreeTest(unittest.TestCase):
    """Compare signed Boolean objectives and both row directions to brute force."""

    def test_random(self) -> None:
        """Exercise infeasibility, conflicting hints, GCDs and fractional optima."""
        rng = Random(84915)  # noqa: S311 - repeatable models
        statuses = set()
        branches = 0
        with TemporaryDirectory() as directory:
            root = Path(directory)
            with trades.batch(root, 1000, direct=False, tree=True) as worker:
                for _ in range(300):
                    n = rng.randint(2, 9)
                    ids = list(range(n))
                    weights = [rng.randint(-3, 3) for _ in ids]
                    rows = []
                    for _ in range(rng.randint(1, 9)):
                        xs = rng.sample(ids, rng.randint(2, n))
                        unit = rng.choice([1, 3, 6])
                        coeff = [unit * rng.choice([-2, -1, 1, 2, 3]) for _ in xs]
                        a, b = sorted([rng.randint(-3, 9), rng.randint(-3, 9)])
                        rows.append((xs, coeff, a, b))
                    problem = ids, weights, ids[::2], rows
                    expected = solutions(problem)
                    stats = {}
                    status, bits, value, bound = trades.loki(
                        problem, root, 1000, tree=True, worker=worker, telemetry=stats
                    )
                    branches += stats["decisions"]
                    statuses.add(status)
                    if not expected:
                        self.assertEqual(status, "infeasible")
                    else:
                        self.assertEqual(status, "optimal")
                        self.assertEqual(value, expected[tuple(bits)])
                        self.assertEqual(value, max(expected.values()))
                        self.assertEqual(value, bound)
        self.assertEqual(statuses, {"optimal", "infeasible"})
        self.assertGreater(branches, 0)
