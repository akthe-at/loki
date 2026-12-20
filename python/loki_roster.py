"""Repair feasible schedules in process using libloki and zero-based IDs."""

import ctypes as c
from array import array
from collections.abc import Sequence
from dataclasses import dataclass

from loki import Stop, _array32, _i32, _i64, _lib

Load = tuple[int, int, int, int]


@dataclass(frozen=True)
class Shift:
    """Hours from a common origin. Night and weekend are 0/1 load flags."""

    start: int
    end: int
    night: int = 0
    weekend: int = 0


@dataclass(frozen=True)
class Limits:
    """Inclusive hours, shifts, nights and weekends, with optional selection prices."""

    lower: Load
    upper: Load
    prices: Load = (0, 0, 0, 0)


@dataclass(frozen=True)
class Result:
    """Proof counts are local. Matching upper_bound certifies the full score."""

    owners: tuple[int, ...]
    score: int
    upper_bound: int
    gain: int
    rounds: int
    screened: int
    recovered: int
    solves: int
    proven: int
    improvements: int
    last_bound: int
    stopped: bool


class _Shift(c.Structure):
    _fields_ = [(name, c.c_int32) for name in ("start", "end", "night", "weekend")]


class _Limits(c.Structure):
    _fields_ = [(name, c.c_int32 * 4) for name in ("lo", "hi", "price")]


class _Options(c.Structure):
    _fields_ = [
        ("seed", c.c_uint64),
        ("time_ns", c.c_int64),
        ("repair_ns", c.c_int64),
        ("rounds", c.c_int32),
        ("per_worker", c.c_int32),
        ("weekly", c.c_int32),
        ("rest", c.c_int32),
    ]


class _Report(c.Structure):
    _fields_ = [
        (name, c.c_int64)
        for name in (
            "score",
            "upper_bound",
            "gain",
            "rounds",
            "screened",
            "recovered",
            "solves",
            "proven",
            "improvements",
            "last_bound",
            "stopped",
        )
    ]


_call = _lib.loki_roster_repair
_call.argtypes = [
    c.POINTER(_Shift),
    c.c_int32,
    c.POINTER(_Limits),
    c.c_int32,
    c.POINTER(c.c_int8),
    c.POINTER(c.c_int32),
    c.POINTER(c.c_int32),
    c.POINTER(c.c_int32),
    c.c_int32,
    c.POINTER(c.c_int32),
    c.c_int32,
    c.POINTER(_Options),
    c.c_void_p,
    c.POINTER(_Report),
]
_call.restype = c.c_int32


def _load(values: Load) -> c.Array:
    if len(values) != 4:
        msg = "expected hours, shifts, nights and weekends"
        raise ValueError(msg)
    return _array32(list(values), "workload")


def repair(
    shifts: Sequence[Shift],
    limits: Sequence[Limits],
    points: Sequence[Sequence[int]],
    owners: Sequence[int],
    *,
    weekly: int,
    rest: int,
    team: Sequence[int] = (),
    released: Sequence[int] = (),
    reference: Sequence[int] | None = None,
    rounds: int = 1,
    per_worker: int = 8,
    seed: int = 0,
    time_limit: float = 0,
    repair_limit: float = 0.012,
    stop: Stop | None = None,
) -> Result:
    """
    Improve a feasible assignment without modifying the input.

    Shifts must be chronological. points[i][p] is -1 for an unavailable worker
    or 0..3 for an eligible assignment. Weekly limits count starts in each
    168-hour block. A reference breaks preference ties by matching owners.

    Omit team and released for seeded selection. An explicit release needs a
    team of 2..4 workers and up to 32 increasing shift IDs for one round.
    Limits are in seconds. Zero time_limit disables the overall deadline.
    """
    n = _i32(len(shifts), "shifts")
    people = _i32(len(limits), "workers")
    result = _array32(list(owners), "owner")
    original = None if reference is None else _array32(list(reference), "reference")
    if len(result) != n or (original is not None and len(original) != n):
        msg = "expected one owner per shift"
        raise ValueError(msg)
    if len(points) != n or any(len(row) != people for row in points):
        msg = "expected a shift by worker preference matrix"
        raise ValueError(msg)
    if not 0 <= seed < 2**64:
        msg = "seed must fit in a uint64"
        raise ValueError(msg)
    if not 0 <= time_limit < 1e9 or not 0 < repair_limit < 1e9:
        msg = "invalid roster time limits"
        raise ValueError(msg)
    if stop is not None and (not isinstance(stop, Stop) or not stop._s):
        msg = "expected an open Stop"
        raise ValueError(msg)
    slots = (_Shift * n)(
        *(
            _Shift(
                _i32(s.start, "start"),
                _i32(s.end, "end"),
                _i32(s.night, "night"),
                _i32(s.weekend, "weekend"),
            )
            for s in shifts
        )
    )
    bounds = (_Limits * people)(
        *(_Limits(_load(w.lower), _load(w.upper), _load(w.prices)) for w in limits)
    )
    data = array("b", (v for row in points for v in row))
    scores = (c.c_int8 * (n * people)).from_buffer(data)
    workers = _array32(list(team), "team")
    ids = _array32(list(released), "released")
    options = _Options(
        seed,
        _i64(max(int(time_limit * 1e9), int(time_limit > 0)), "time_limit"),
        _i64(max(int(repair_limit * 1e9), 1), "repair_limit"),
        _i32(rounds, "rounds"),
        _i32(per_worker, "per_worker"),
        _i32(weekly, "weekly"),
        _i32(rest, "rest"),
    )
    report = _Report()
    code = _call(
        slots,
        n,
        bounds,
        people,
        scores,
        result,
        original,
        workers,
        _i32(len(workers), "team"),
        ids,
        _i32(len(ids), "released"),
        c.byref(options),
        stop._s if stop is not None else None,
        c.byref(report),
    )
    if code != 0:
        msg = "invalid roster, infeasible assignment or invalid repair options"
        raise ValueError(msg)
    return Result(
        tuple(result),
        report.score,
        report.upper_bound,
        report.gain,
        report.rounds,
        report.screened,
        report.recovered,
        report.solves,
        report.proven,
        report.improvements,
        report.last_bound,
        bool(report.stopped),
    )
