"""Check every bound against exhaustive ED completions without using repair rows."""

import unittest
from itertools import combinations, product
from random import Random

import screening
import trades
import workload
from test_trades import tiny


@unittest.skipUnless(screening.LIBRARY.exists(), "build the ED screening helper first")
class ScreeningTest(unittest.TestCase):
    """Test multiple team orders, loads, rest conflicts, leave and fixed work."""

    def test_exhaustive(self) -> None:
        """Include exact and flexible bands, overnight leave and the week boundary."""
        case = tiny()
        case.update(
            slots=[
                [7, 19, "S0"],
                [16, 25, "S1"],
                [31, 37, "S2"],
                [54, 63, "S3"],
                [126, 135, "S1"],
                [160, 169, "S2"],
                [170, 176, "S0"],
            ],
            hours=[6, 36],
            capacity=4,
            weekly=2,
            weekend=2,
        )
        start = [0, 1, 0, 2, 1, 2, 3]
        case["sites"][1].remove("S0")
        case["away"][3] = [1]
        rng = Random(11)  # noqa: S311 - reproducible preferences
        team = [2, 0, 3, 1]
        results = set()
        for release in combinations(range(len(start)), 4):
            case["preferred"] = [
                [f"S{rng.randrange(4)}", rng.randrange(3)] for _ in team
            ]
            bands = [[(6, 36), (1, 4), (0, 1), (0, 2)]] * 4
            bands[1] = [(18, 18), (2, 2), (1, 1), (1, 1)]
            before = workload.measure(case, start, bands)["points"]
            s = workload.Schedule(case, start, bands)
            best = 0
            for choices in product(team, repeat=len(release)):
                roster = start.copy()
                for i, p in zip(release, choices, strict=True):
                    roster[i] = p
                try:
                    score = workload.measure(case, roster, bands)
                except ValueError:
                    continue
                if not score["penalty"]:
                    best = max(best, score["points"] - before)
            results.add(best > 0)
            index = screening.Index(s, trades.available_points(s))
            self.assertEqual(
                index.priced(team, set(release)),
                screening.priced(s, team, set(release), calendar=True),
            )
            split = index.priced(team, set(release), split=True)
            self.assertGreaterEqual(split, best)
            self.assertLessEqual(split, index.priced(team, set(release)))
            self.assertEqual(
                split,
                screening.priced(s, team, set(release), calendar=True, split=True),
            )
            for flag in (False, True):
                for bound in (
                    screening.independent(s, team, set(release), rest=flag),
                    screening.priced(s, team, set(release), calendar=flag),
                ):
                    self.assertGreaterEqual(bound, best, release)
        self.assertEqual(results, {False, True})

    def test_split(self) -> None:
        """Six hours of slack admit two fractional points but no nine-hour job."""
        case = tiny()
        case["preferred"][1] = ["S2", 1]
        case["hours"] = [0, 18]
        bands = [[(0, 15), (0, 2), (0, 1), (0, 1)]] * 4
        s = workload.Schedule(case, list(range(4)), bands)
        index = screening.Index(s, trades.available_points(s))
        self.assertEqual(index.priced([0, 1], {1}), 2)
        self.assertEqual(index.priced([0, 1], {1}, split=True), 0)
        self.assertGreater(index.priced([0, 1], {0, 1}, split=True), 0)

    def test_index_after_rotation(self) -> None:
        """A single index follows changed owners, fixed work and weekly loads."""
        case = tiny()
        bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        s = workload.Schedule(case, list(range(4)), bands)
        index = screening.Index(s, trades.available_points(s))
        team = [2, 1, 3, 0]
        self.assertEqual(index.priced(team, set(team)), 4)
        for i in team:
            s.move(i, (i - 1) % 4)
        self.assertEqual(index.priced(team, set(team)), 0)
        self.assertEqual(index.priced([1, 0], {1}), 0)

    def test_tight(self) -> None:
        """A profitable transfer may require a compensating job to be released."""
        case = tiny()
        bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        s = workload.Schedule(case, list(range(4)), bands)
        self.assertEqual(screening.independent(s, [0, 1], {1}, rest=True), 1)
        self.assertEqual(screening.priced(s, [0, 1], {1}, calendar=True), 0)
        self.assertEqual(screening.priced(s, [0, 1], {0, 1}, calendar=True), 1)
        self.assertEqual(
            screening.priced(s, [0, 1, 2, 3], set(range(4)), calendar=True), 4
        )

    def test_compatibility(self) -> None:
        """A welcome extra job can be incompatible with a released incumbent."""
        case = tiny()
        case["hours"] = [0, 36]
        case["capacity"] = 4
        case["preferred"][0] = ["S1", 0]
        bands = [[(0, 36), (0, 4), (0, 1), (0, 1)]] * 4
        for weekly, rest in ((1, 12), (3, 16)):
            case.update(weekly=weekly, rest=rest)
            case["sites"][1] = ["S1"]
            s = workload.Schedule(case, list(range(4)), bands)
            self.assertEqual(screening.priced(s, [0, 1], {0, 1}, calendar=False), 1)
            self.assertEqual(screening.priced(s, [0, 1], {0, 1}, calendar=True), 0)
            # Now both jobs can move together and restore compatibility.
            case["sites"][1].append("S0")
            s = workload.Schedule(case, list(range(4)), bands)
            self.assertEqual(screening.priced(s, [0, 1], {0, 1}, calendar=True), 1)
