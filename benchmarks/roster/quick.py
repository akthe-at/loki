"""Opt-in native ranking for the four-physician ED sampler."""

import ctypes
import sys
from array import array
from itertools import pairwise
from random import Random
from struct import pack

import pricing
import screening
import workload
from checks import require


class Draws(Random):
    """Buffer the same 32-bit words for Python team draws and Odin shuffles."""

    def __init__(self, seed: int) -> None:
        """Use the ordinary CPython seed before buffering draws."""
        super().__init__(seed)
        self.words = memoryview(b"").cast("I")
        self.pos = 0

    def refill(self) -> None:
        """Keep unused words in front of the next batch from the generator."""
        batch = super().getrandbits(16384 * 8).to_bytes(16384, "little")
        data = self.words[self.pos :].tobytes() + batch
        self.words = memoryview(data).cast("I")
        self.pos = 0

    def getrandbits(self, k: int) -> int:
        """Read a small draw from the high bits of the next generator word."""
        require(0 < k <= 32, "unsupported sampler draw")
        if self.pos == len(self.words):
            self.refill()
        self.pos += 1
        return self.words[self.pos - 1] >> (32 - k)


class Selector(pricing.Selector):
    """Use the reference targets, with stable sorting and tie breaks in Odin."""

    def __init__(
        self, s: workload.Schedule, scores: list, prices: pricing.Prices
    ) -> None:
        """Pack eligible costs once, reserving -1 for excluded recipients."""
        super().__init__(s, scores, prices)
        require(
            sys.byteorder == "little" and array("i").itemsize == 4,
            "unsupported word format",
        )
        self.cost = array(
            "i",
            (
                v if score >= 0 else -1
                for row, points in zip(prices.cost, scores, strict=True)
                for v, score in zip(row, points, strict=True)
            ),
        )
        require(
            min(self.cost) >= -1 and max(self.cost) < 2**31 - 1, "unsupported costs"
        )
        self.snapshot = None
        self.out = (ctypes.c_int32 * 33)()
        self.rank = screening._library().ed_rank
        ptr, integer = ctypes.c_void_p, ctypes.c_int32
        self.rank.argtypes = [
            ptr,
            integer,
            ptr,
            ptr,
            integer,
            integer,
            ptr,
            integer,
            integer,
            ptr,
        ]
        self.rank.restype = integer

    def _release(self, team: list, i: int | None, rng: Random, count: int) -> set:
        if not isinstance(rng, Draws):
            return super()._release(team, i, rng, count)
        require(1 <= count <= 8 and len(team) == 4, "unsupported release")
        if self.snapshot is not self.last:
            self.snapshot = self.last
            self.work = b"".join(work_row(jobs) for jobs in self.s.work)
        while True:
            if len(rng.words) - rng.pos < 512:
                rng.refill()
            used = self.rank(
                self.cost.buffer_info()[0],
                len(self.s.work),
                self.work,
                pack("=4i", *team),
                count,
                -1 if i is None else i,
                rng.words.obj,
                rng.pos,
                len(rng.words),
                self.out,
            )
            if used >= 0:
                rng.pos = used
                return set(self.out[1 : 1 + self.out[0]])
            rng.refill()


def work_row(jobs: set) -> bytes:
    """Prefix up to 40 sorted shift IDs by their count, with trailing padding."""
    require(len(jobs) <= 40, "unsupported workload")
    return pack("=41i", len(jobs), *sorted(jobs), *([0] * (40 - len(jobs))))


class Index(screening.Index):
    """Refresh each packed calendar on changes to that physician's work set."""

    def __init__(self, s: workload.Schedule, scores: list) -> None:
        """Check the chronological ID invariant once per instance."""
        super().__init__(s, scores)
        require(
            all(a[0] <= b[0] for a, b in pairwise(s.case["slots"])),
            "unsorted intervals",
        )
        self.previous = [None] * len(s.work)
        self.rows = [None] * len(s.work)
        self.ordered = screening._library().ed_ordered_screen
        ptr, integer = ctypes.c_void_p, ctypes.c_int32
        self.ordered.argtypes = [
            ptr,
            ptr,
            integer,
            ptr,
            ptr,
            integer,
            ptr,
            integer,
            integer,
            ptr,
        ]
        self.ordered.restype = integer

    def _evaluate(
        self,
        team: list[int],
        ids: list[int],
        *,
        split: bool,
        candidates: ctypes.Array | None,
    ) -> int:
        s = self.schedule
        require(len(team) == 4 and len(ids) <= 32 and split, "unsupported screen")
        for p in team:
            if self.previous[p] != s.work[p]:
                self.previous[p] = s.work[p].copy()
                slack = []
                for v, (lo, hi) in zip(s.loads[p], s.bands[p], strict=True):
                    slack.extend((v - lo, hi - v))
                self.rows[p] = work_row(s.work[p]) + screening.BANDS.pack(*slack)
        return self.ordered(
            self.slots,
            self.points,
            len(s.work),
            pack("=4i", *team),
            pack(f"={len(ids)}i", *ids),
            len(ids),
            b"".join(map(self.rows.__getitem__, team)),
            s.case["weekly"],
            s.case["rest"],
            candidates,
        )
