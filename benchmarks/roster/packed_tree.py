"""In-process ED tree solves with an optional secondary assignment objective."""

import ctypes
from array import array
from collections.abc import Callable
from functools import cache
from time import perf_counter_ns

import projection
import runner
from checks import require

LIBRARY = runner.BINARY.with_name("roster-packed.so")
NS = 1_000_000


@cache
def _adapter() -> Callable:
    library = ctypes.CDLL(str(LIBRARY))
    call = library.run_packed
    call.argtypes = [
        ctypes.c_void_p,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int64),
    ]
    call.restype = ctypes.c_int32
    return call


def solve(weights: list, hints: list, rows: list, ns: int, stats: dict) -> tuple:
    """Serialize signed interval rows into a private, native-endian buffer."""
    n = len(weights)
    require(1 <= n <= 128 and ns > 0, "unsupported packed repair")
    flags = [0] * n
    for x in hints:
        flags[x] = 1
    values = weights + flags
    for ids, coeff, lo, hi in rows:
        require(len(ids) == len(coeff), "misaligned row")
        values.extend((len(ids), lo, hi))
        values.extend(ids)
        values.extend(coeff)
    data = array("i", values)
    require(data.itemsize == 4, "expected 32-bit integers")
    out = (ctypes.c_int64 * (6 + n))()
    code = _adapter()(data.buffer_info()[0], len(data), n, ns, out)
    require(0 <= code <= 3, "invalid packed input")
    stats.update(
        build_ms=out[0] / NS, solve_ms=out[1] / NS, lp_ns=out[2], decisions=out[3]
    )
    status = ("unknown", "feasible", "optimal", "infeasible")[code]
    return status, [x for x, v in enumerate(out[6:]) if v], out[4], out[5]


def _refine(
    reduced: projection.Projection,
    bits: list,
    score: int,
    reference: list,
    deadline: int,
    stats: dict,
) -> list:
    """Pin the projected optimum. Retain the primary witness on timeout."""
    _, weights, _, rows = reduced.problem
    bonus, offset = reduced.objective(reference)
    before = sum(bonus[x] for x in bits) + offset
    stats.update(tie_status="timeout", tie_before=before, tie_after=before)
    target = (list(range(len(weights))), weights, score, score)
    extra = {}
    left = deadline - perf_counter_ns()
    if left <= 0:
        return bits
    status, chosen, value, bound = solve(bonus, bits, [*rows, target], left, extra)
    stats["tie_s"] = extra["solve_ms"] / 1000
    require(status != "infeasible", "lost primary optimum")
    if status != "optimal" or perf_counter_ns() > deadline:
        return bits
    require(
        value == bound
        and value == sum(bonus[x] for x in chosen)
        and value + offset >= before,
        "invalid tie optimum",
    )
    stats.update(tie_status="optimal", tie_after=value + offset)
    return chosen if value + offset > before else bits


def repair(problem: tuple, ms: int, reference: list | None, stats: dict) -> tuple:
    """Maximize preferences first, then retain as many reference owners as possible."""
    pairs, original, hints, _ = problem
    reduced = projection.Projection(problem)
    _, weights, seed, rows = reduced.problem
    if not weights:
        return "optimal", hints, reduced.offset, reduced.offset
    deadline = perf_counter_ns() + ms * NS
    status, bits, value, bound = solve(weights, seed, rows, ms * NS, stats)
    if status in ("unknown", "infeasible"):
        return status, [], None, None
    score = value + reduced.offset
    if (
        reference is not None
        and status == "optimal"
        and score > sum(original[x] for x in hints)
    ):
        bonus = [int(reference[i] == p) for i, p in pairs]
        stats["primary"] = [pairs[x] for x in reduced.restore(bits) if x not in hints]
        bits = _refine(reduced, bits, value, bonus, deadline, stats)
        require(
            sum(bonus[x] for x in reduced.restore(bits)) == stats["tie_after"],
            "invalid tie score",
        )
    return status, reduced.restore(bits), score, bound + reduced.offset


def restore(problem: tuple, start: list, ms: int, stats: dict) -> list:
    """Restore original owners while keeping the current preference score."""
    pairs, weights, hints, _ = problem
    reduced = projection.Projection(problem)
    if not reduced.kept:
        stats.update(tie_status="fixed", tie_before=0, tie_after=0)
        return []
    score = sum(weights[x] for x in hints)
    bonus = [int(start[i] == p) for i, p in pairs]
    bits = _refine(
        reduced,
        reduced.problem[2],
        score - reduced.offset,
        bonus,
        perf_counter_ns() + ms * NS,
        stats,
    )
    restored = reduced.restore(bits)
    require(
        sum(weights[x] for x in restored) == score
        and sum(bonus[x] for x in restored) == stats["tie_after"]
        and len(restored) == len(hints)
        and {pairs[x][0] for x in restored} == {pairs[x][0] for x in hints},
        "invalid restoration",
    )
    return [pairs[x] for x in restored if x not in hints]
