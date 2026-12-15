"""Check group semantics without using the optimizer or OPB rows."""

import unittest
from collections import Counter

import cases
import neighborhoods as lns


def choices(data: dict, kind: str) -> list[set[str]]:
    """Decode each group back into full positions and reject partial choices."""
    names = list(data["slots"])
    width = len(data["staff"])
    result = []
    for line in lns.groups(data, kind).splitlines():
        counts = Counter(names[i // width] for i in set(map(int, line.split())))
        if set(counts.values()) != {width}:
            msg = f"incomplete alternatives in {kind}"
            raise AssertionError(msg)
        result.append(set(counts))
    return result


class NeighborhoodTest(unittest.TestCase):
    """Application groups include both incumbent and replacement assignments."""

    def test_roster(self) -> None:
        """Check time windows, substitute sets and specialist shifts."""
        data = lns.balanced(101)
        slots = data["slots"]
        days = choices(data, "days")
        self.assertEqual(days[1], {s for s in slots if slots[s]["start"] < 48})
        self.assertEqual(len(days[1] & days[2]), 4)
        self.assertEqual(
            set.union(*choices(data, "scarce")),
            {s for s in slots if s.endswith(".N")},
        )
        for person in data["staff"]:
            expected = {
                s
                for s in slots
                if person in data["eligible"][slots[s]["role"]]
                and s not in data["unavailable"][person]
                and slots[s]["start"] < 168
            }
            self.assertIn(expected, choices(data, "worker"))

    def test_review(self) -> None:
        """Every case belongs to its category and eligible reviewers."""
        data = lns.balanced(103, review=True)
        self.assertEqual(len(choices(data, "category")), 4)
        self.assertEqual(set.union(*choices(data, "worker")), set(data["slots"]))

    def test_recount(self) -> None:
        """Reject a forged preference count and an overloaded reviewer."""
        data = cases.generate("alternate", 0)
        data.update(full=True, preferred={"0.0.D": ["B"], "0.0.N": ["A"]})
        roster = {"0.0.D": "A", "0.0.N": "B"}
        self.assertEqual(cases.check(data, roster, 0), 0)
        with self.assertRaisesRegex(ValueError, "claimed"):
            cases.check(data, roster, 2)
        data["capacity"] = {"A": 0}
        with self.assertRaisesRegex(ValueError, "capacity"):
            cases.check(data, roster, 0)
