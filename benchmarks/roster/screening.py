"""Preference gain bounds for targeted releases from a checked fair ED roster."""

import ctypes
from array import array
from functools import cache
from struct import Struct, pack

import ed
import runner
import workload
from checks import require

LIBRARY = runner.BINARY.with_name("ed-screen.so")
# Job in screen/prices.odin. The slack buffer holds four pairs per physician.
JOB = Struct("=15i")
BANDS = Struct("=8i")
# Candidate in prices.odin holds 32 destination bytes and a rounding flag.
SOURCES = ("root", "without", "with")
CANDIDATE_BYTES = 33
Candidates = ctypes.c_ubyte * (len(SOURCES) * CANDIDATE_BYTES)


@cache
def _library() -> ctypes.CDLL:
    lib = ctypes.CDLL(str(LIBRARY))
    bound = lib.ed_priced
    bound.argtypes = [
        ctypes.c_char_p,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_char_p,
        ctypes.c_int32,
        ctypes.c_int32,
    ]
    bound.restype = ctypes.c_int32
    return lib


def independent(s: workload.Schedule, team: list, released: set, *, rest: bool) -> int:
    """Optimize each shift independently, optionally excluding fixed rest conflicts."""
    fixed = {p: s.work[p] - released for p in team} if rest else {}
    return sum(
        max(
            s.points[i][p]
            for p in team
            if p in s.eligible[i] and (not rest or fixed[p].isdisjoint(s.conflicts[i]))
        )
        - s.points[i][s.roster[i]]
        for i in released
    )


def priced(
    s: workload.Schedule,
    team: list,
    released: set,
    *,
    calendar: bool,
    split: bool = False,
) -> int:
    """Price changes relative to the incumbent, including both workload band edges."""
    require(2 <= len(team) <= 4 and len(released) <= 32, "unsupported release size")
    fixed = [s.work[p] - released for p in team]
    pad = [0] * (4 - len(team))
    jobs = []
    weekly = s.case["weekly"]
    for i in sorted(released):
        a, b, _ = s.case["slots"][i]
        scores = [
            s.points[i][p]
            if p in s.eligible[i] and fixed[k].isdisjoint(s.conflicts[i])
            else -1
            for k, p in enumerate(team)
        ]
        remaining = [weekly - s.weeks[p][s.week[i]] for p in team]
        jobs.append(
            JOB.pack(
                a,
                b,
                team.index(s.roster[i]),
                *s.attrs[i],
                *scores,
                *pad,
                *remaining,
                *pad,
            )
        )
    bands = []
    for p in team:
        slack = []
        for v, (lo, hi) in zip(s.loads[p], s.bands[p], strict=True):
            slack.extend((v - lo, hi - v))
        bands.append(BANDS.pack(*slack))
    return _library().ed_priced(
        b"".join(jobs),
        len(jobs),
        len(team),
        b"".join(bands),
        s.case["rest"] if calendar else -1,
        split,
    )


class Index:
    """Pack static slot data once. Send fresh work lists for every certificate."""

    def __init__(self, s: workload.Schedule, scores: list[list[int]]) -> None:
        """Snapshot immutable eligibility and slot data for this schedule."""
        self.schedule = s
        slot = Struct("=6i")
        self.slots = b"".join(
            slot.pack(a, b, *attrs)
            for (a, b, _), attrs in zip(s.case["slots"], s.attrs, strict=True)
        )
        self.points = b"".join(array("b", row).tobytes() for row in scores)
        self.bound = _library().ed_indexed_screen
        ptr, integer = ctypes.c_char_p, ctypes.c_int32
        self.bound.argtypes = [
            ptr,
            ptr,
            integer,
            ptr,
            integer,
            ptr,
            integer,
            ptr,
            ptr,
            integer,
            integer,
            integer,
            ctypes.POINTER(ctypes.c_ubyte),
        ]
        self.bound.restype = integer

    def priced(
        self, team: list[int], released: set[int], *, split: bool = False
    ) -> int:
        """Use the same calendar certificate as priced with a compact input."""
        return self._evaluate(team, sorted(released), split=split, candidates=None)

    def _evaluate(
        self,
        team: list[int],
        ids: list[int],
        *,
        split: bool,
        candidates: ctypes.Array | None,
    ) -> int:
        s = self.schedule
        require(2 <= len(team) <= 4 and len(ids) <= 32, "unsupported release size")
        work = []
        bands = []
        for p in team:
            work.append(len(s.work[p]))
            work.extend(s.work[p])
            for v, (lo, hi) in zip(s.loads[p], s.bands[p], strict=True):
                bands.extend((v - lo, hi - v))
        return self.bound(
            self.slots,
            self.points,
            len(s.work),
            pack(f"={len(team)}i", *team),
            len(team),
            pack(f"={len(ids)}i", *ids),
            len(ids),
            pack(f"={len(work)}i", *work),
            pack(f"={len(bands)}i", *bands),
            s.case["weekly"],
            s.case["rest"],
            split,
            candidates,
        )

    def recover(
        self, team: list[int], released: set[int], *, suggestion: dict | None = None
    ) -> tuple:
        """Try root and split assignments against the same integer certificate."""
        ids = sorted(released)
        candidates = Candidates()
        bound = self._evaluate(team, ids, split=True, candidates=candidates)
        if suggestion is not None:
            suggestion.clear()
        if bound:
            for k, source in enumerate(SOURCES):
                offset = CANDIDATE_BYTES * k
                changes = {
                    i: team[q - 1]
                    for i, q in zip(
                        ids, candidates[offset : offset + len(ids)], strict=True
                    )
                    if q
                }
                if k == 0 and suggestion is not None:
                    suggestion.update(changes)
                if changes and attains(self.schedule, changes, bound):
                    if candidates[offset + 32]:
                        source += "-rounded"
                    return bound, list(changes.items()), source
        return bound, [], None


def attains(s: workload.Schedule, changes: dict[int, int], bound: int) -> bool:
    """Verify all shifts of every affected physician from the original case."""
    case = s.case

    def points(i: int, p: int) -> int:
        a, _, site = case["slots"][i]
        preferred, band = case["preferred"][p]
        return (site == preferred) + 2 * (a % 24 // 8 == band)

    if sum(points(i, p) - points(i, s.roster[i]) for i, p in changes.items()) != bound:
        return False
    # The incumbent is checked. One owner per shift is preserved by replacement.
    # Everyone outside this set retains their entire schedule unchanged.
    affected = sorted(set(changes.values()) | {s.roster[i] for i in changes})
    local = {p: k for k, p in enumerate(affected)}
    subset = {
        key: [case[key][p] for p in affected] for key in ("sites", "away", "preferred")
    }
    slots, roster = [], []
    for i, p in enumerate(s.roster):
        if p in local:
            slots.append(case["slots"][i])
            roster.append(local[changes.get(i, p)])
    try:
        report = ed.verify(
            dict(case, **subset, slots=slots, optimize=False), roster, None
        )
    except ValueError:
        return False
    return all(
        lo <= load[key] <= hi
        for p, load in zip(affected, report["loads"], strict=True)
        for key, (lo, hi) in zip(workload.DIMENSIONS, s.bands[p], strict=True)
    )
