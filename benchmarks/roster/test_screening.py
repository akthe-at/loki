"""Check every bound against exhaustive ED completions without using repair rows."""

import unittest
from itertools import combinations, product
from pathlib import Path
from random import Random
from unittest.mock import patch

import quick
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
            value, changes, source = index.recover(team, set(release))
            self.assertEqual(
                quick.Index(s, trades.available_points(s)).recover(team, set(release)),
                (value, changes, source),
            )
            self.assertEqual(value, split)
            self.assertEqual(bool(changes), bool(source))
            if changes:
                roster = start.copy()
                for i, p in changes:
                    self.assertIn(i, release)
                    roster[i] = p
                score = workload.measure(case, roster, bands)
                self.assertEqual(score["penalty"], 0)
                self.assertEqual(score["points"] - before, best)
                self.assertEqual(value, best)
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

    def test_recovery(self) -> None:
        """Only a checked bound match can replace a positive-bound solve."""
        from trade_bench import (
            COUNTS,
            GUIDED,
            PACKED,
            PROJECTED,
            RECOVER,
            STABLE,
            TREE,
            check_bounds,
            step,
        )

        case = tiny()
        bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        team = [2, 1, 3, 0]
        s = workload.Schedule(case, list(range(4)), bands)
        index = screening.Index(s, trades.available_points(s))
        rng = Random(1)  # noqa: S311 - fixed release
        for arm in RECOVER:
            event = {}
            args = (s, arm, rng, Path(), 4, 1, 12, None, event)
            with (
                patch("trades.select", return_value=(team, set(team))) as select,
                patch("trades.repair", return_value=([], "unknown", None)) as repair,
            ):
                changes, status, ub = step(*args, index=index)
                self.assertEqual(
                    (status, ub, event["source"]), ("recovered", 4, "root")
                )
                self.assertEqual(dict(changes), {i: (i - 1) % 4 for i in team})
                event.update(status=status, ub=ub, changes=changes, gain=4)
                check_bounds(arm, event)
                with self.assertRaisesRegex(ValueError, "invalid recovered"):
                    check_bounds(arm, dict(event, gain=3))
                select.return_value = (team, {0})
                self.assertEqual(step(*args, index=index), ([], "screened", 0))
                repair.assert_not_called()
                select.return_value = (team, set(team))
                with patch("screening.attains", return_value=False):
                    self.assertEqual(step(*args, index=index), ([], "unknown", None))
                if arm in PACKED:
                    repair.assert_called_once_with(
                        s,
                        team,
                        set(team),
                        "packed-counts",
                        Path(),
                        12,
                        None,
                        reference=s.roster if arm == STABLE else None,
                        telemetry=event,
                    )
                    continue
                backend = (
                    "tree" if arm in (TREE, "loki-priced-counts") else arm.split("-")[0]
                )
                repair.assert_called_once_with(
                    s,
                    team,
                    set(team),
                    backend + "-counts" if arm in COUNTS else backend,
                    Path(),
                    12,
                    None,
                    **(
                        {"suggestion": dict(changes)}
                        if arm in (GUIDED, PROJECTED)
                        else {}
                    ),
                    **({"project": True} if arm == PROJECTED else {}),
                )

    def test_split_candidates(self) -> None:
        """Split bonuses can suggest a roster but must never enter its score."""
        case = tiny()
        case.update(hours=[0, 36], capacity=4)
        team = list(range(4))
        for source, preferences, hours, expected in (
            (
                "with",
                [(3, 0), (0, 1), (3, 1), (2, 1)],
                [(3, 9), (0, 18), (3, 12), (6, 9)],
                3,
            ),
            (
                "without-rounded",
                [(2, 0), (3, 1), (3, 0), (0, 0)],
                [(9, 18), (0, 9), (6, 15), (3, 12)],
                5,
            ),
        ):
            case["preferred"] = [[f"S{site}", band] for site, band in preferences]
            bands = [[limit, (0, 2), (0, 1), (0, 1)] for limit in hours]
            s = workload.Schedule(case, team, bands)
            index = screening.Index(s, trades.available_points(s))
            bound, changes, origin = index.recover(team, set(team))
            self.assertEqual((origin, bound), (source, expected))
            roster = team.copy()
            for i, p in changes:
                roster[i] = p
            before = workload.measure(case, team, bands)
            after = workload.measure(case, roster, bands)
            self.assertEqual(after["penalty"], 0)
            self.assertEqual(after["points"] - before["points"], bound)

    def test_independent_candidate_check(self) -> None:
        """An apparent gain can break fixed work, leave, or exact fair bands."""
        case = tiny()
        bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        s = workload.Schedule(case, list(range(4)), bands)
        self.assertFalse(screening.attains(s, {1: 0}, 1))
        self.assertFalse(screening.attains(s, {1: 0, 0: 1}, 2))
        self.assertTrue(screening.attains(s, {1: 0, 0: 1}, 1))
        case["away"][0] = [1]
        self.assertFalse(screening.attains(s, {1: 0, 0: 1}, 1))
        case["away"][0] = []
        s.bands = [[(9, 18), (1, 2), (0, 0), (0, 0)]] * 4
        case["hours"] = [0, 18]
        s.bands[1] = [(0, 18), (0, 2), (0, 0), (0, 0)]
        self.assertTrue(screening.attains(s, {1: 0}, 1))
        case["rest"] = 16
        self.assertFalse(screening.attains(s, {1: 0}, 1))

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
