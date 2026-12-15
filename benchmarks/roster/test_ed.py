"""Validate the six-month inputs and the independent application checker."""

import json
import tempfile
import unittest
from collections import Counter
from itertools import combinations, product
from pathlib import Path

import championship
import ed
import opb
import scorecard


class EmergencyTest(unittest.TestCase):
    """Protect the timetable, rule boundaries and experiment design."""

    def test_timetable(self) -> None:
        """Count the actual intervals, including shifts ending on the next date."""
        case = ed.generate(1001)
        slots = case["slots"]
        self.assertEqual(len(case["sites"]), 70)
        self.assertEqual(len(slots), 2548)
        self.assertEqual(sum(b - a for a, b, _ in slots), 22386)
        self.assertEqual(
            Counter(s for _, _, s in slots),
            {"Site A": 182, "Site B": 910, "Site C": 1456},
        )
        self.assertEqual(sum(b > 24 * (a // 24 + 1) for a, b, _ in slots), 546)
        self.assertEqual(len(set(map(tuple, slots))), len(slots))
        self.assertEqual(max(b for _, b, _ in slots), 182 * 24 + 8)

    def test_rest(self) -> None:
        """Compare maximal cliques with every incompatible pair over two days."""
        slots = ed.generate(1001)["slots"][:28]
        work = [(a, b, i) for i, (a, b, _) in enumerate(slots)]
        pairs = {(i, j) for (_, b, i), (c, _, j) in combinations(work, 2) if c - b < 12}
        self.assertEqual(
            {pair for group in ed.cliques(work, 12) for pair in combinations(group, 2)},
            pairs,
        )

    def test_checker(self) -> None:
        """Reject corrupt witnesses, including overnight leave at another site."""
        case = {
            "slots": [[15, 24, "Site B"], [36, 45, "Site C"], [143, 152, "Site C"]],
            "sites": [["Site C", "Site B"], ["Site C"]],
            "away": [[], [6]],
            "weekly": 3,
            "rest": 12,
            "hours": [0, 27],
            "capacity": 3,
            "weekend": 1,
            "nights": 1,
            "preferred": [["Site C", 1], ["Site C", 2]],
            "optimize": True,
        }
        roster = [0, 0, 0]
        report = ed.verify(case, roster, 6)
        self.assertEqual(report["loads"][0]["nights"], 1)
        for bad, change, reason in [
            ([0, 0], {}, "incomplete"),
            ([1, 0, 0], {}, "eligibility"),
            ([0, 0, 1], {}, "leave"),
            ([0, 0, -1], {}, "physician"),
            (roster, {"rest": 13}, "rest"),
            (roster, {"weekly": 2}, "weekly"),
            (roster, {"capacity": 2}, "capacity"),
            (roster, {"nights": 0}, "night"),
            (roster, {"weekend": 0}, "weekend"),
            (roster, {"hours": [0, 26]}, "hours"),
            (roster, {"hours": [1, 27]}, "hours"),
        ]:
            with (
                self.subTest(reason=reason),
                self.assertRaisesRegex(ValueError, reason),
            ):
                ed.verify(case | change, bad, 6)
        with self.assertRaisesRegex(ValueError, "score"):
            ed.verify(case, roster, 7)

    def test_enumeration(self) -> None:
        """Compare every assignment on a tiny two-site model with the OPB rows."""
        data = {
            "slots": [
                [7, 19, "Site A"],
                [15, 24, "Site C"],
                [31, 43, "Site A"],
                [47, 56, "Site C"],
            ],
            "sites": [["Site C", "Site A"], ["Site C", "Site A"], ["Site C"]],
            "away": [[], [2], []],
            "weekly": 2,
            "rest": 12,
            "hours": [9, 24],
            "capacity": 2,
            "weekend": 0,
            "nights": 1,
            "preferred": [["Site A", 0], ["Site C", 1], ["Site C", 2]],
            "greedy": [0, 1, 0, 2],
        }
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            ed.write(root, "tiny", data, "ed-points")
            problem = opb.read(root / "tiny.opb")
            source = json.loads((root / "tiny.json").read_text())
        index = {tuple(key): x for x, key in enumerate(source["assignments"], 1)}
        valid, encoded = set(), set()
        for roster in product(range(3), repeat=4):
            score = sum(
                (site == data["preferred"][p][0])
                + 2 * (a // 8 % 3 == data["preferred"][p][1])
                for (a, _, site), p in zip(data["slots"], roster, strict=True)
            )
            try:
                ed.verify(source["case"], list(roster), score)
                valid.add(roster)
            except ValueError:
                pass
            try:
                opb.verify(problem, [index[key] for key in enumerate(roster)], -score)
                encoded.add(roster)
            except (KeyError, ValueError):
                pass
        self.assertGreater(len(valid), 1)
        self.assertEqual(encoded, valid)

    def test_reference(self) -> None:
        """A valid independent roster rules out bad bounds and false infeasibility."""
        case = dict(ed.generate(1002), optimize=False)
        points = ed.verify(case, case["greedy"], None)["points"]
        data = {"case": dict(case, optimize=True)}
        for status, bound in [("infeasible", None), ("feasible", points - 1)]:
            with self.assertRaisesRegex(ValueError, "contradicts"):
                ed.validate(data, {"status": status}, None, None, bound, hinted=False)
        trial = {
            "id": "0",
            "name": "ed-points-1002",
            "block": 0,
            "score": points + 1,
            "first_score": points,
            "upper": points + 3,
            "status": "feasible",
            "witness_id": "0",
            "greedy_score": points,
        }
        events = [{"id": "0", "ms": t, "cost": -points - t} for t in (0, 1)]
        scorecard.annotate([trial], events)
        self.assertEqual(trial["beat_greedy_ms"], 1)

    def test_starts(self) -> None:
        """Change suggestions independently from variable order on each calendar."""
        for seed in ed.SEEDS:
            trials = [
                (name, mode)
                for name, (_, kind, draw) in ed.population().items()
                if draw == seed
                for _, _, _, mode, _ in ed.blocks("champ-ed-starts", name, kind, draw)
            ]
            original = f"ed-hours-{seed}"
            self.assertEqual(
                trials,
                [
                    (original, "cold"),
                    (original, "hints"),
                    (original + "-twin", "ordered"),
                    (original + "-twin", "warm"),
                ],
            )

    def test_population(self) -> None:
        """Pin the paired inputs and check the exact sparse partial hint."""
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            jobs = championship.plan(root, "champ-ed")
            self.assertEqual(len(jobs), 39)
            championship.verify_lock(root, split="ed")
            for seed in ed.SEEDS:
                for suffix in ("", "-twin"):
                    name = f"ed-hours-{seed}{suffix}"
                    data = json.loads((root / f"{name}.json").read_text())
                    path = root / f"{name}.hints"
                    hints = list(map(int, path.read_text().split()))
                    self.assertEqual(len(hints), 2352)
                    self.assertEqual(hints == list(range(1, 2353)), bool(suffix))
                    self.assertEqual(
                        [tuple(data["assignments"][i - 1]) for i in hints],
                        list(enumerate(data["case"]["greedy"][:2352])),
                    )
            (root / "ed-hours-1001.hints").write_text("1")
            with self.assertRaisesRegex(ValueError, "changed"):
                championship.verify_lock(root, split="ed")
