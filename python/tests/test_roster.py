"""Cross-check the native schedule repair against complete assignment enumeration."""

import itertools
import random
import sys
import unittest
from collections.abc import Iterator
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from loki import Stop
from loki_roster import Limits, Shift, repair


def load(jobs: list[Shift]) -> tuple[int, int, int, int]:
    """Recompute the four loads from the assigned shifts."""
    return (
        sum(s.end - s.start for s in jobs),
        len(jobs),
        sum(s.night for s in jobs),
        sum(s.weekend for s in jobs),
    )


def assignments(n: int, owners: list[int], ids: list[int]) -> Iterator[list[int]]:
    """Enumerate possible reassignments, keeping every other owner fixed."""
    for values in itertools.product(range(n), repeat=len(ids)):
        out = owners.copy()
        for i, p in zip(ids, values, strict=True):
            out[i] = p
        yield out


class TestRoster(unittest.TestCase):
    """Check the schedule binding against the original constraints."""

    def test_enumeration(self) -> None:
        """Test partial releases, fixed conflicts, workload bands and tied scores."""
        rng = random.Random(3162)  # noqa: S311 - repeatable test cases
        for case in range(80):
            self.check_release(case, rng)

    def check_release(self, case: int, rng: random.Random) -> None:
        """Compare a generated repair and its optional secondary optimum."""
        n = 2 + case % 3
        owners = [i % n for i in range(7)]
        shifts = [
            Shift(
                i * 10,
                i * 10 + rng.choice([6, 9, 12]),
                rng.randrange(2),
                rng.randrange(2),
            )
            for i in range(7)
        ]
        points = [
            [rng.randint(0 if p == owner else -1, 3) for p in range(n)]
            for owner in owners
        ]
        limits = []
        for p in range(n):
            values = load([s for s, q in zip(shifts, owners, strict=True) if q == p])
            a, b, c, d = (max(0, v - rng.randrange(2)) for v in values)
            lo = (a, b, c, d)
            e, f, g, h = (v + rng.randrange(2) for v in values)
            hi = (e, f, g, h)
            limits.append(Limits(lo, hi))
        ids = sorted(rng.sample(range(7), 5))
        ref = [rng.randrange(n) for _ in owners]

        def evaluate(out: list[int] | tuple[int, ...]) -> tuple[int, int] | None:
            if any(
                points[i][p] < 0 or (i not in ids and p != owners[i])
                for i, p in enumerate(out)
            ):
                return None
            for p, w in enumerate(limits):
                jobs = [s for s, q in zip(shifts, out, strict=True) if p == q]
                if len(jobs) > 4 or any(
                    a.end + 6 > b.start for a, b in itertools.pairwise(jobs)
                ):
                    return None
                if any(
                    not a <= v <= b
                    for a, v, b in zip(w.lower, load(jobs), w.upper, strict=True)
                ):
                    return None
            return sum(points[i][p] for i, p in enumerate(out)), sum(
                ref[i] == p for i, p in enumerate(out)
            )

        optimum = max(
            candidate
            for out in assignments(n, owners, ids)
            if (candidate := evaluate(out)) is not None
        )
        for reference in (None, ref):
            result = repair(
                shifts,
                limits,
                points,
                owners,
                weekly=4,
                rest=6,
                team=list(reversed(range(n))),
                released=ids,
                reference=reference,
                repair_limit=1,
            )
            actual = evaluate(result.owners)
            self.assertEqual(result.proven, 1)
            self.assertEqual(result.score, optimum[0])
            if actual is None:
                self.fail("invalid repair")
            self.assertEqual(actual[0], result.score)
            self.assertGreaterEqual(result.upper_bound, result.score)
            self.assertEqual(result.last_bound, result.gain)
            if reference is not None:
                self.assertEqual(actual, optimum)

    def test_week_boundary_and_screen(self) -> None:
        """A transfer across the week boundary is legal but an extra start is not."""
        limits = [Limits((0, 0, 0, 0), (30, 3, 3, 3))] * 2
        for start, expected in [(167, 0), (168, 3)]:
            result = repair(
                [Shift(0, 8), Shift(start, start + 6)],
                limits,
                [[2, -1], [3, 0]],
                [0, 1],
                weekly=1,
                rest=8,
                team=[0, 1],
                released=[1],
            )
            self.assertEqual(result.gain, expected)
            self.assertEqual(result.screened, int(expected == 0))

    def test_selection_and_stop(self) -> None:
        """Check automatic selection, re-screening and cancellation."""
        shifts = [Shift(0, 8), Shift(24, 32)]
        limits = [Limits((8, 1, 0, 0), (8, 1, 0, 0))] * 2
        owners = [0, 1]
        args = (shifts, limits, [[0, 3], [3, 0]], owners)
        result = repair(*args, weekly=1, rest=8, rounds=10)
        self.assertEqual((result.owners, result.score, result.screened), ((1, 0), 6, 9))
        self.assertEqual(owners, [0, 1])
        with Stop() as stop:
            stop.request()
            stopped = repair(*args, weekly=1, rest=8, stop=stop)
            self.assertTrue(stopped.stopped)
            self.assertEqual(stopped.rounds, 0)
            self.assertEqual(stopped.owners, tuple(owners))

    def test_signed_price_bound(self) -> None:
        """One worker can collect at most one high score across both shifts."""
        shifts = [Shift(0, 8), Shift(24, 32)]
        limits = [
            Limits((8, 1, 0, 0), (8, 1, 0, 0), (0, 3 * 360360, 0, 0)),
            Limits((8, 1, 0, 0), (8, 1, 0, 0)),
        ]
        result = repair(shifts, limits, [[3, 0], [3, 0]], [0, 1], weekly=1, rest=8)
        self.assertEqual((result.score, result.upper_bound), (3, 3))

    def test_bad_inputs(self) -> None:
        """Reject malformed inputs before solving."""
        limits = [Limits((0, 0, 0, 0), (20, 2, 2, 2))] * 2
        for owners, points in [
            ([1], [[1, -1]]),
            ([0], [[1]]),
            ([2], [[0, 1]]),
            ([], [[1, 2]]),
            ([0], [[4, 0]]),
        ]:
            with self.assertRaises(ValueError):
                repair([Shift(0, 8)], limits, points, owners, weekly=1, rest=8)
        with self.assertRaises(OverflowError):
            repair([Shift(0, 8)], limits, [[1, 0]], [2**32], weekly=1, rest=8)
