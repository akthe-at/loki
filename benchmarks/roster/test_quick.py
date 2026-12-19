"""Check that native ED selection and screening preserve the reference stream."""

import unittest
from random import Random

import ed
import pricing
import quick
import screening
import trades
import workload
from test_trades import tiny


@unittest.skipUnless(screening.LIBRARY.exists(), "build the ED screening helper first")
class QuickTest(unittest.TestCase):
    """Replay across buffer boundaries, ties, ownership changes and fixed work."""

    def test_stream(self) -> None:
        """Compare full-size shuffles, target insertion and the next draw."""
        case = ed.generate(9301)
        s = workload.Schedule(case, case["greedy"], workload.targets(case))
        scores = trades.available_points(s)
        # Arbitrary integer prices create ties, exclusions and negative gains.
        prices = pricing.Prices(s, [(i * 7, i * 23, 0, 0) for i in range(len(s.work))])
        plain = pricing.Selector(s, scores, prices)
        fast = quick.Selector(s, scores, prices)
        rng = Random(17)  # noqa: S311 - replay
        draws = quick.Draws(17)
        for j in range(256):
            if j == 128:
                p, q = s.roster[0], s.roster[1]
                # Swap two eligible owners to exercise the work cache.
                for i in sorted(s.work[p]):
                    for k in sorted(s.work[q]):
                        if s.fits(p, k, i) and s.fits(q, i, k):
                            s.move(i, q)
                            s.move(k, p)
                            break
                    else:
                        continue
                    break
                self.assertNotEqual(fast.last, s.roster)
            count = j % 8 + 1
            self.assertEqual(plain.select(rng, count), fast.select(draws, count))
            self.assertEqual(rng.getrandbits(32), draws.getrandbits(32))

    def test_cache(self) -> None:
        """Refresh work on a same-size swap and cross a week boundary."""
        case = tiny()
        case["slots"] = [
            [7, 16, "S0"],
            [20, 29, "S1"],
            [160, 169, "S2"],
            [168, 177, "S3"],
        ]
        s = workload.Schedule(
            case, [0, 1, 2, 3], [[(0, 18), (0, 2), (0, 1), (0, 1)]] * 4
        )
        scores = trades.available_points(s)
        fast = quick.Index(s, scores)
        ref = screening.Index(s, scores)
        for p, q in [(0, 1), (1, 0), (0, 1)]:
            s.move(0, p)
            s.move(1, q)
            for release in [set(), {0}, {3}, {0, 1, 2, 3}, {1, 2}, {0, 2, 3}]:
                team = [3, 1, 2, 0]
                self.assertEqual(
                    fast.recover(team, release), ref.recover(team, release)
                )
