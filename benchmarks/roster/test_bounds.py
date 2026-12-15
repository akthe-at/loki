"""Guard the fresh objective-bound population and the measurement protocol."""

import tempfile
import unittest
from pathlib import Path

import championship


class BoundsTest(unittest.TestCase):
    """Check holdout identity without measuring holdout performance."""

    def test_frozen_inputs(self) -> None:
        """Both historical populations remain separate from v3."""
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(
                championship.freeze_bounds(Path(directory)),
                championship.BOUNDS_LOCK.read_text(),
            )
        old = championship.population() | championship.blind_population()
        draws = championship.bounds_population()
        self.assertEqual(len(draws), 24)
        seeds = {x[2] for x in draws.values()}
        self.assertEqual(len(seeds), 20)
        self.assertTrue(seeds.isdisjoint(x[2] for x in old.values()))
