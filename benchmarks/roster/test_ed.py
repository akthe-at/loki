"""Validate the six-month inputs and the independent application checker."""

import json
import re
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
                ed.validate(data, {"status": status}, None, None, bound)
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
                (name, mode, arm)
                for name, (_, kind, draw) in ed.population().items()
                if draw == seed
                for _, _, _, mode, arms in ed.blocks(
                    "champ-ed-starts", name, kind, draw
                )
                for arm in arms
            ]
            original = f"ed-hours-{seed}"
            self.assertEqual(
                trials,
                [
                    (original, "cold", "default"),
                    (original, "hints", "default"),
                    (original, "hints", "priority"),
                    (original + "-twin", "ordered", "default"),
                    (original + "-twin", "warm", "default"),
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

    def test_exchange(self) -> None:
        """Only suggestions may differ across the three starts."""
        self.assertTrue(set(ed.EXCHANGE).isdisjoint(ed.SEEDS + ed.HOLDOUT))
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            jobs = championship.plan(root, "champ-ed-exchange")
            self.assertEqual(len(jobs), 36)
            for seed in ed.EXCHANGE:
                names = [
                    f"ed-points-{seed}-{mode}-ordinary"
                    for mode in ("prefix", "full", "exchange")
                ]
                for ext in ("opb", "json"):
                    self.assertEqual(
                        len({(root / f"{n}.{ext}").read_bytes() for n in names}), 1
                    )
                prefix, full, improved = [
                    list(map(int, (root / f"{n}.hints").read_text().split()))
                    for n in names
                ]
                data = json.loads((root / f"{names[0]}.json").read_text())
                case = data["case"]
                self.assertEqual(prefix, full[: ed.PREFIX])
                self.assertEqual(
                    [data["assignments"][x - 1][1] for x in full], case["greedy"]
                )
                self.assertEqual(len(improved), len(case["slots"]))
                stats = {"status": "unknown"}
                ed.validate(data, stats, None, None, None, hints=improved)
                self.assertGreater(stats["start_score"], stats["greedy_score"] * 1.2)
                actual = [data["assignments"][x - 1][1] for x in improved]
                for i in range(0, len(full), ed.WEEK_SLOTS):
                    week = slice(i, i + ed.WEEK_SLOTS)
                    self.assertCountEqual(actual[week], case["greedy"][week])
                with self.assertRaisesRegex(ValueError, "contradicts bound"):
                    ed.validate(
                        data,
                        stats,
                        None,
                        None,
                        stats["start_score"] - 1,
                        hints=improved,
                    )
                improved[1] = improved[0]
                with self.assertRaisesRegex(ValueError, "duplicate shift"):
                    ed.validate(data, stats, None, None, None, hints=improved)

    def test_balanced_starts(self) -> None:
        """Keep each physician's weekly counts, hours, weekends and nights."""
        self.assertTrue(
            set(ed.BALANCED).isdisjoint(ed.SEEDS + ed.HOLDOUT + ed.EXCHANGE)
        )
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            jobs = championship.plan(root, "champ-ed-balanced")
            self.assertEqual(len(jobs), 12)
            for name in ed.population("ed-balanced"):
                data = json.loads((root / f"{name}.json").read_text())
                case = dict(data["case"], optimize=False)
                ids = map(int, (root / f"{name}.hints").read_text().split())
                roster = [data["assignments"][x - 1][1] for x in ids]
                before = ed.verify(case, case["greedy"], None)
                after = ed.verify(case, roster, None)
                self.assertEqual(after["loads"], before["loads"])
                self.assertGreater(after["points"], before["points"] * 1.2)
                for i in range(0, len(roster), ed.WEEK_SLOTS):
                    week = slice(i, i + ed.WEEK_SLOTS)
                    self.assertCountEqual(roster[week], case["greedy"][week])

    def test_exchange_rest(self) -> None:
        """A swap must respect assignments on both sides of a week boundary."""
        case = {
            "sites": [["a"], ["a"]],
            "slots": [[156, 162, "a"], [168, 174, "a"], [184, 190, "a"]],
            "preferred": [["a", 0], ["a", 2]],
            "away": [[], []],
            "weekly": 1,
            "capacity": 2,
            "nights": 0,
            "weekend": 1,
            "hours": [6, 12],
            "greedy": [0, 1, 0],
            "rest": 12,
        }
        self.assertEqual(ed.exchange(case), [0, 1, 0])
        case["rest"] = 6
        self.assertEqual(ed.exchange(case), [0, 0, 1])
        self.assertEqual(case["greedy"], [0, 1, 0])

    def test_priority_inputs(self) -> None:
        """Compare every sparse row and cost after undoing the ID permutation."""
        self.assertTrue(set(ed.SEEDS).isdisjoint(ed.HOLDOUT))
        for split, suite, seeds in (
            ("ed-priority", "champ-ed-priority", ed.SEEDS),
            ("ed-holdout", "champ-ed-holdout", ed.HOLDOUT),
        ):
            with tempfile.TemporaryDirectory() as d:
                root = Path(d)
                jobs = championship.plan(root, suite)
                championship.verify_lock(root, split=split)
                self.assertEqual({j["data_seed"] for j in jobs}, set(seeds))
                for seed in seeds:
                    points = f"ed-points-{seed}"
                    hours = f"ed-hours-{seed}"
                    self._same_encoding(root, points + "-ordinary", points)
                    self._same_encoding(root, hours, hours + "-twin")
                    if split == "ed-priority":
                        self._same_encoding(root, hours, hours + "-shuffled")
                        self._prefixes(root, hours)

    def _same_encoding(self, root: Path, original: str, other: str) -> None:
        def read(name: str) -> tuple:
            data = json.loads((root / f"{name}.json").read_text())
            hints = list(map(int, (root / f"{name}.hints").read_text().split()))
            return data["case"], list(map(tuple, data["assignments"])), hints

        case, assignments, hints = read(original)
        twin, permuted, suggestions = read(other)
        self.assertEqual(case, twin)
        self.assertNotEqual(assignments, permuted)
        ids = {key: i for i, key in enumerate(assignments, 1)}
        self.assertEqual(len(ids), len(assignments))
        self.assertEqual(len(ids), len(permuted))
        self.assertEqual(set(ids), set(permuted))
        lookup = [0, *(ids[key] for key in permuted)]
        self.assertEqual([lookup[x] for x in suggestions], hints)
        self.assertEqual(
            [assignments[x - 1] for x in hints],
            list(enumerate(case["greedy"][: ed.PREFIX])),
        )
        pattern = re.compile(r"x([0-9]+)")
        with (
            (root / f"{original}.opb").open() as a,
            (root / f"{other}.opb").open() as b,
        ):
            for expected, row in zip(a, b, strict=True):
                self.assertEqual(
                    pattern.sub(lambda m: f"x{lookup[int(m[1])]}", row), expected
                )

    def _prefixes(self, root: Path, name: str) -> None:
        def hints(suffix: str) -> list[int]:
            return list(map(int, (root / f"{name}{suffix}.hints").read_text().split()))

        full = hints("")
        for suffix in ("-4w", "-12w", "-noisy"):
            for ext in ("opb", "json"):
                self.assertEqual(
                    (root / f"{name}{suffix}.{ext}").read_bytes(),
                    (root / f"{name}.{ext}").read_bytes(),
                )
        for weeks in (4, 12):
            self.assertEqual(hints(f"-{weeks}w"), full[: weeks * ed.WEEK_SLOTS])
        noisy = hints("-noisy")
        self.assertEqual(
            sum(a != b for a, b in zip(noisy, full, strict=True)), ed.PREFIX // 10
        )
        data = json.loads((root / f"{name}.json").read_text())
        self.assertEqual(
            [data["assignments"][x - 1][0] for x in noisy], list(range(ed.PREFIX))
        )
        roster = data["case"]["greedy"]
        true_ids = [
            x for x, (i, p) in enumerate(data["assignments"], 1) if roster[i] == p
        ]
        stats = {"status": "feasible", "solve_ms": 1}
        ed.validate(data, stats, {"true_ids": true_ids}, None, None, hints=noisy)
        self.assertEqual(stats["retained"], ed.PREFIX - ed.PREFIX // 10)
