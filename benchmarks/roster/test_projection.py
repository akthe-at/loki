"""Prove equivalence on small ED releases with mixed assignment domains."""

import unittest
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import projection
import runner
import trades
import workload
from test_trades import tiny


def schedule() -> workload.Schedule:
    """One forced shift, two binary shifts and one three-way choice."""
    case = tiny()
    case["sites"] = [["S0"], ["S1", "S2"], ["S2", "S3"], ["S1", "S2", "S3"]]
    bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
    return workload.Schedule(case, list(range(4)), bands)


def solutions(problem: tuple) -> dict:
    """Enumerate every Boolean assignment and score the feasible ones."""
    pairs, weights, _, rows = problem
    out = {}
    for bits in product((0, 1), repeat=len(pairs)):
        if all(
            lo <= sum(bits[x] * c for x, c in zip(ids, coeff, strict=True)) <= hi
            for ids, coeff, lo, hi in rows
        ):
            out[tuple(i for i, v in enumerate(bits) if v)] = sum(
                v * w for v, w in zip(bits, weights, strict=True)
            )
    return out


class ProjectionTest(unittest.TestCase):
    """The feasible assignments and preference differences must be unchanged."""

    def test_bijection(self) -> None:
        """Check both polarities, the constant offset and all signed constraints."""
        s = schedule()
        pairs, w, hints, rows = trades.model(s, list(range(4)), set(range(4)))
        full = solutions((pairs, w, hints, rows))
        self.assertGreater(len(full), 1)
        for chosen in [hints, [0, 2, 3, 7]]:
            reduced = projection.Projection((pairs, w, chosen, rows))
            self.assertEqual(len(reduced.fixed), 1)
            self.assertEqual(len(reduced.opposite), 2)
            self.assertEqual(len(reduced.kept), 5)
            self.assertEqual(reduced.restore(reduced.problem[2]), chosen)
            mapped = {
                tuple(reduced.restore(list(bits))): v + reduced.offset
                for bits, v in solutions(reduced.problem).items()
            }
            self.assertEqual(mapped, full)

    def test_constant_constraint(self) -> None:
        """A contradictory constant row must fail closed."""
        with self.assertRaisesRegex(ValueError, "inconsistent constant"):
            projection.Projection(([(0, 0)], [0], [0], [([0], [1], 0, 0)]))

    @unittest.skipUnless(runner.BINARY.exists(), "build the roster adapter first")
    def test_signed_model(self) -> None:
        """Check signed OPB coefficients and reconstruction against the original ED."""
        s = schedule()
        team = list(range(4))
        with TemporaryDirectory() as directory:
            for release in (set(team), {0}):
                full = trades.model(s, team, release)
                optimum = max(solutions(full).values()) - sum(
                    full[1][x] for x in full[2]
                )
                changes, status, upper = trades.repair(
                    s,
                    team,
                    release,
                    "loki",
                    Path(directory),
                    1000,
                    project=True,
                    suggestion={},
                )
                self.assertEqual((status, upper), ("optimal", optimum))
                roster = s.roster.copy()
                for i, p in changes:
                    roster[i] = p
                result = workload.measure(s.case, roster, s.bands)
                self.assertEqual(result["penalty"], 0)
                self.assertEqual(result["points"], 8 + optimum)
