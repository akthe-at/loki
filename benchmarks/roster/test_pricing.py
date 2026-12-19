"""Check global preference certificates independently of the LP optimizer."""

import unittest
from itertools import accumulate, product
from random import Random
from unittest.mock import patch

import pricing
import trades
import workload
from test_scarcity import fixture
from test_trades import tiny


class PricingTest(unittest.TestCase):
    """Include adversarial prices, asymmetric eligibility and changing ownership."""

    def test_signed_prices(self) -> None:
        """Exhaust all assignments and bound every zero-cost roster."""
        case = tiny()
        case["away"][2] = [0]
        case["sites"][1].remove("S2")
        case["slots"][3] = [160, 169, "S3"]
        bands = [[(9, 18), (1, 2), (0, 1), (0, 1)]] * 4
        s = workload.Schedule(case, list(range(4)), bands)
        feasible = []
        for roster in product(range(4), repeat=4):
            try:
                score = workload.measure(case, list(roster), bands)
            except ValueError:
                continue
            if score["penalty"] == 0:
                feasible.append(score["points"])
        self.assertGreater(len(feasible), 1)
        rng = Random(19)  # noqa: S311 - deterministic multipliers
        for _ in range(30):
            rows = [tuple(rng.randint(-500000, 500000) for _ in band) for band in bands]
            prices = pricing.Prices(s, rows)
            self.assertGreaterEqual(prices.upper, max(feasible))
            bound = pricing.check(case, bands, rows, duration=True)
            self.assertGreaterEqual(bound, max(feasible))
            self.assertLessEqual(bound, prices.upper)
            self.assertEqual(pricing.check(case, bands, rows), prices.upper)
            for i, eligible in enumerate(s.eligible):
                self.assertEqual(min(prices.cost[i][q] for q in eligible), 0)

    def test_duration_counts(self) -> None:
        """Compare optimized enumeration with all count tuples on signed rewards."""
        rng = Random(421)  # noqa: S311 - enumeration
        for _ in range(200):
            prefix = []
            for _ in range(4):
                rewards = [rng.randrange(-8, 9) for _ in range(rng.randrange(5))]
                prefix.append(
                    list(accumulate(sorted(rewards, reverse=True), initial=0))
                )
            lo, hi = sorted(rng.sample(range(61), 2))
            n, m = sorted(rng.sample(range(9), 2))
            x, y = sorted(rng.sample(range(5), 2))
            band = [(lo, hi), (n, m), (x, y), (0, 10)]
            feasible = [
                prefix[0][a] + prefix[1][b] + prefix[2][c] + prefix[3][d]
                for a, b, c, d in product(*(range(len(row)) for row in prefix))
                if lo <= 6 * a + 9 * (b + c) + 12 * d <= hi
                and n <= a + b + c + d <= min(m, 6)
                and x <= c <= y
            ]
            if feasible:
                self.assertEqual(pricing._best_load(prefix, band, 6), max(feasible))
            else:
                with self.assertRaisesRegex(ValueError, "no feasible"):
                    pricing._best_load(prefix, band, 6)

    def test_strict_duration_bound(self) -> None:
        """The same eligible nine-hour jobs cannot supply an extra shift."""
        case = tiny()
        bands = [[(9, 9), (1, 2), (0, 1), (0, 1)]] * 4
        prices = [(0, pricing.SCALE, 0, 0)] * 4
        self.assertEqual(pricing.check(case, bands, prices), 16)
        self.assertEqual(pricing.check(case, bands, prices, duration=True), 12)

    def test_tight_bound(self) -> None:
        """Every doctor wants the next shift, so a rotation meets the bound."""
        case = tiny()
        bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        s = workload.Schedule(case, list(range(4)), bands)
        rows = [(0, 0, 0, 0)] * 4
        upper = pricing.check(case, bands, rows)
        self.assertEqual(upper, workload.measure(case, [3, 0, 1, 2], bands)["points"])
        self.assertEqual(upper, pricing.Prices(s, rows).upper)

    def test_invalid_data(self) -> None:
        """Reject floating prices, missing physicians and misaligned hours."""
        s = fixture()
        rows = [(0, 0, 0, 0)] * len(s.work)
        for bad in (rows[:-1], [(1.5, 0, 0, 0), *rows[1:]]):
            with self.assertRaises(ValueError):
                pricing.Prices(s, bad)
            with self.assertRaises(ValueError):
                pricing.check(s.case, s.bands, bad)
        s.case["slots"][1][1] += 1
        with self.assertRaises(ValueError):
            pricing.check(s.case, s.bands, rows)

    def test_release(self) -> None:
        """An eligible lower-cost recipient may lose raw points."""
        s = fixture()
        rows = [(0, 0, 0, 0)] * len(s.work)
        rows[1] = (0, 4 * pricing.SCALE, 0, 0)
        rows[0] = (0, -pricing.SCALE, 0, 0)
        prices = pricing.Prices(s, rows)
        selector = pricing.Selector(s, trades.available_points(s), prices)
        rng = Random(3)  # noqa: S311 - deterministic sampling
        with (
            patch.object(rng, "randrange", return_value=1),
            patch.object(
                rng,
                "choice",
                side_effect=lambda seq: 1 if seq is selector.bad else seq[0],
            ),
        ):
            team, released, _ = selector.select(rng, 1)
        self.assertEqual(team[:2], [1, 0])
        self.assertIn(1, released)
        self.assertLess(s.points[1][0], s.points[1][1])
        s.move(1, 2)
        selector.select(rng, 1)
        self.assertEqual(selector.last, s.roster)

    def test_gap_decomposition(self) -> None:
        """The gap is assignment loss plus unused value at workload endpoints."""
        s = fixture()
        rows = [(i - 6, -2 * i, i, -i) for i in range(len(s.work))]
        prices = pricing.Prices(s, rows)
        loss = sum(prices.cost[i][p] for i, p in enumerate(s.roster))
        points = sum(s.points[i][p] for i, p in enumerate(s.roster))
        for p, row in enumerate(rows):
            slack = sum(
                max(v * (lo - x), v * (hi - x))
                for v, x, (lo, hi) in zip(row, s.loads[p], s.bands[p], strict=True)
            )
            self.assertEqual(prices.unused(s, p), slack > 0)
            loss += slack
        self.assertEqual(prices.upper - points, loss // pricing.SCALE)

    def test_tampered_certificate(self) -> None:
        """Replay must reconstruct the upper bound instead of trusting the trace."""
        from trade_bench import verify

        case = tiny()
        bands = [[(9, 9), (1, 1), (0, 0), (0, 0)]] * 4
        event = {
            "prices": [[0] * 4] * 4,
            "upper": 11,
            "status": "screened",
            "t": 1,
            "gain": 0,
            "ub": 0,
            "screen_ub": 0,
            "changes": [],
        }
        with patch.object(workload, "targets", return_value=bands):
            with self.assertRaisesRegex(ValueError, "global bound drift"):
                verify(case, list(range(4)), "loki-priced", [event], 6)
            event["upper"] = 12
            result = verify(case, list(range(4)), "loki-priced", [event], 6)
            self.assertEqual(result["upper"], 12)
