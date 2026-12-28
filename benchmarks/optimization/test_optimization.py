"""Offline unit tests for problem translation, validation and paired summaries."""

import csv
import unittest
from dataclasses import replace
from io import BytesIO
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from checks import check_block, validate
from problems import Problem, Row, generated, generated_cases, tiny
from public import orlib, sack, wcnf, williams
from report import summarize
from solvers import native_row


def trial(**changes: object) -> dict:
    """Return an optimum for max 3x + 2y - 7 subject to x+y<=1."""
    r = {
        "arm": "test",
        "ms": 10,
        "rep": 0,
        "status": "optimal",
        "value": -4,
        "bound": -4,
        "values": [1, 0],
        "first_ns": 50,
        "last_ns": 70,
        "setup_ns": 5,
        "solve_ns": 100,
        "elapsed_ns": 110,
        "route": "test",
    }
    return {**r, **changes}


class InputTest(unittest.TestCase):
    """Check that the original problems survive translation."""

    def test_regression(self) -> None:
        """Detect changes in RNG order and model identity."""
        self.assertEqual(len(list(generated_cases("regression"))), 120)
        self.assertEqual(
            generated("hybrid", 510001).digest,
            "313f538ddb617661f14b22f2ebd78774c64e8aac662f88ef40a34b5cfdbe79e5",
        )
        self.assertEqual(
            [p.exhaustive() for p in tiny()],
            [-12, -1, 4, 7, 22, "infeasible", "infeasible"],
        )

    def test_public(self) -> None:
        """Check indices, decimal scaling, offsets and objective signs."""
        (p,) = orlib("scp", b"2 3 5 6 2 2 1 2 2 2 3")
        self.assertEqual(p.exhaustive(), 6)
        (p,) = orlib("mknap1", b"1 2 1 3.4 3.4 3 2 2 3")
        self.assertEqual((p.scale, p.exhaustive(), p.expected), (10, 34, 34))
        p = sack("xiang/KP", b"2 10 0.25 4 0.3 9.5")
        self.assertEqual((p.scale, p.exhaustive()), (100, 30))
        with self.assertRaises(ValueError):
            list(orlib("scp", b"1 2 3 4 1 2 99"))

    def test_wcnf(self) -> None:
        """Check both directions of every penalty over all assignments."""
        p = wcnf("small", b"c test\np wcnf 2 4 20\n20 1 2 0\n7 1 0\n3 -2 0\n5 -1 2 0\n")
        self.assertEqual((p.offset, p.exhaustive()), (7, 3))
        for a, b, c in product(range(2), repeat=3):
            valid = (a or b) and c == (a and not b)
            self.assertEqual(p.valid((a, b, c)), bool(valid))
            if valid:
                self.assertEqual(p.score((a, b, c)), 7 * (1 - a) + 3 * b + 5 * c)
        with self.assertRaises(ValueError):
            replace(p, offset=0).score((1, 1, 0))
        with self.assertRaises(ValueError):
            wcnf("broken", b"p wcnf 1 1 3\n3 2 0\n")

    def test_williams(self) -> None:
        """Read just the selected rows in item order, without solution files."""

        def archive(index: int, optimum: int) -> bytes:
            data = BytesIO()
            with ZipFile(data, "w") as output:
                output.writestr(
                    "instances_n0002.csv",
                    "instance_id,family,n,replicate,capacity,optimal_status,"
                    "optimal_objective_value\n"
                    f"a,example,2,5,4,proven_optimal,{optimum}\n"
                    "b,example,2,6,4,proven_optimal,1\n",
                )
                output.writestr(
                    "items_n0002.csv",
                    f"instance_id,item_index,weight,profit\na,1,3,7\na,{index},2,6\n",
                )
            return data.getvalue()

        (p,) = williams("n0002", archive(2, 7))
        self.assertEqual(
            (p.name, p.expected, p.exhaustive()), ("williams-example/a", 7, 7)
        )
        (alternate,) = williams("n0002", archive(2, 9))
        self.assertEqual(p.digest, alternate.digest)
        with self.assertRaises(ValueError):
            list(williams("n0002", archive(1, 7)))

    def test_native(self) -> None:
        """Never strengthen a weighted or mixed row during native conversion."""
        row = Row((0, 1), (1, 1), 1, 1)
        self.assertEqual(native_row(row, 2), "exact")
        self.assertEqual(native_row(replace(row, low=0), 2), "at-most")
        self.assertEqual(native_row(replace(row, high=2), 2), "clause")
        self.assertEqual(native_row(replace(row, coefficients=(1, 2)), 2), "linear")
        self.assertEqual(native_row(row, 1), "linear")


class ResultTest(unittest.TestCase):
    """Replay failures must be visible even under optimized Python."""

    p = Problem("test/example", (3, 2), (Row((0, 1), (1, 1), 0, 1),), offset=-7)

    def test_corruption(self) -> None:
        """Reject invalid values, infeasible answers and incompatible bounds."""
        validate(self.p, trial())
        validate(replace(self.p, maximize=False), trial(status="feasible", bound=-7))
        for bad in [
            trial(values=[2, 0]),
            trial(values=[1]),
            trial(values=[1, 1]),
            trial(values=[True, 0]),
            trial(value=3),
            trial(status="infeasible"),
            trial(status="unknown"),
            trial(bound=-5),
            trial(bound=-3),
            trial(last_ns=20),
            trial(elapsed_ns=99),
        ]:
            with self.assertRaises(ValueError):
                validate(self.p, bad)

    def test_block(self) -> None:
        """A timeout's bound cannot exclude a reference or a sibling witness."""
        config = {
            "budgets": [10],
            "arms": ["test"],
            "repeats": 1,
            "reference_ms": 0,
            "extend_ms": 0,
            "trace": True,
        }
        block = {
            "name": self.p.name,
            "digest": self.p.digest,
            "reference": None,
            "trials": [trial()],
        }
        self.assertEqual(check_block(self.p, block, config), -4)
        config["reference_ms"] = 50
        prior = {**block, "reference": trial()}
        self.assertEqual(check_block(self.p, prior, config), -4)
        prior["reference"] = trial(value=-5, bound=-5, values=[0, 1])
        with self.assertRaisesRegex(ValueError, "conflicting references"):
            check_block(self.p, prior, config)
        config["reference_ms"] = 0
        unknown = trial(
            status="unknown", values=None, value=None, first_ns=None, last_ns=None
        )
        for bad in [
            [],
            [trial(), trial()],
            [trial(rep=1)],
            [trial(bound=-5, value=-5, values=[0, 1])],
            [{**unknown, "bound": -5}],
            [{**unknown, "status": "infeasible", "bound": None}],
        ]:
            with self.assertRaises(ValueError):
                check_block(self.p, {**block, "trials": bad}, config)

    def test_pairs(self) -> None:
        """Three repetitions of the same win count as one instance win."""
        with TemporaryDirectory() as d:
            root = Path(d)
            runs = [
                trial(arm="a"),
                trial(arm="b", status="feasible", values=[0, 1], value=-5),
            ]
            summarize(
                root,
                {"arms": ["a", "b"], "repeats": 3},
                {"family/id": (True, -4, runs * 3)},
            )
            with (root / "pairs.csv").open() as data:
                pair = next(csv.DictReader(data))
            self.assertEqual(
                (pair["proofs_win"], pair["score_win"], pair["both_proved"]),
                ("1", "1", "0"),
            )
