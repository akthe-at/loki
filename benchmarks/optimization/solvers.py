"""Single-worker adapters with the same wall limit, seed and model."""

import ctypes as ct
import sys
import time
from array import array
from dataclasses import dataclass
from pathlib import Path
from time import perf_counter_ns

from problems import Problem, Row, require


@dataclass
class Result:
    """Only a feasible status carries a witness. Null bounds are unavailable."""

    status: str
    route: str
    value: int | None
    bound: int | None
    values: list[int] | None
    setup_ns: int
    solve_ns: int
    elapsed_ns: int
    first_ns: int | None
    last_ns: int | None
    branches: int
    conflicts: int
    rows: int


class _Report(ct.Structure):
    _fields_ = [
        ("status", ct.c_char_p),
        ("route", ct.c_char_p),
        *(
            (name, ct.c_int64)
            for name in (
                "value",
                "bound",
                "setup_ns",
                "elapsed_ns",
                "first_ns",
                "last_ns",
                "decisions",
                "conflicts",
                "solutions",
                "rows",
            )
        ),
    ]


def _loki_time_ns() -> int:
    """Use the same monotonic clock as Odin's time.tick_now for nested timers."""
    if sys.platform == "linux":
        # Python's perf_counter can slew relative to Odin over long solves.
        return time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW)
    return perf_counter_ns()


class Loki:
    """Load a private build of adapter.odin once, then use a fresh model per trial."""

    def __init__(self, library: Path) -> None:
        """Resolve the single entry point of the benchmark library."""
        self.call = ct.CDLL(str(library.resolve())).optimization_solve
        self.call.restype = None
        self.call.argtypes = [
            ct.POINTER(ct.c_int64),
            *[ct.c_int64] * 5,
            ct.POINTER(ct.c_int64),
            ct.POINTER(_Report),
        ]

    def solve(self, p: Problem, ms: int, *, auto: bool, trace: bool) -> Result:
        """Pack domains, objective and two-sided rows. All IDs are zero-based."""
        start = _loki_time_ns()
        data = array("q", (p.nbool, len(p.integers)))
        for pair in p.integers:
            data.extend(pair)
        data.extend(p.costs)
        for row in p.rows:
            data.extend((row.low, row.high, len(row.ids)))
            data.extend(row.ids)
            data.extend(row.coefficients)
        raw = (ct.c_int64 * len(data)).from_buffer(data)
        answer = (ct.c_int64 * len(p.costs))()
        r = _Report()
        packed = _loki_time_ns() - start
        self.call(raw, len(data), ms, p.maximize, auto, trace, answer, ct.byref(r))
        status = r.status.decode()
        sat = status in ("optimal", "feasible")
        values = list(answer) if sat else None
        elapsed = _loki_time_ns() - start
        require((r.solutions > 0) == sat, (status, r.solutions))
        return Result(
            status,
            r.route.decode(),
            r.value + p.offset if sat else None,
            r.bound + p.offset if status != "infeasible" else None,
            values,
            packed + r.setup_ns,
            r.elapsed_ns,
            elapsed,
            r.first_ns if sat else None,
            r.last_ns if sat and trace else None,
            r.decisions,
            r.conflicts,
            r.rows,
        )


def native_row(row: Row, nbool: int) -> str:
    """Use a native Boolean constraint only when it represents the exact row."""
    if any(i >= nbool for i in row.ids) or len(set(row.ids)) != len(row.ids):
        return "linear"
    weights = row.coefficients
    if all(a == 1 for a in weights) and row.high == 1 and row.low in (0, 1):
        return "exact" if row.low else "at-most"
    if (
        all(abs(a) == 1 for a in weights)
        and row.low == 1 - weights.count(-1)
        and row.high == weights.count(1)
    ):
        return "clause"
    return "linear"


def cp_sat(p: Problem, ms: int, *, native: bool, trace: bool = False) -> Result:
    """Use the same linear rows or equivalent native Boolean constraints."""
    from ortools.sat.python import cp_model as cp

    class Trace(cp.CpSolverSolutionCallback):
        first: int | None = None
        last: int | None = None

        def on_solution_callback(self) -> None:
            self.last = round(self.wall_time * 1e9)
            if self.first is None:
                self.first = self.last

    start = perf_counter_ns()
    model = cp.CpModel()
    xs = [model.new_bool_var("") for _ in range(p.nbool)]
    xs.extend(model.new_int_var(lo, hi, "") for lo, hi in p.integers)
    for row in p.rows:
        variables = [xs[i] for i in row.ids]
        kind = native_row(row, p.nbool) if native else "linear"
        if kind == "exact":
            model.add_exactly_one(variables)
        elif kind == "at-most":
            model.add_at_most_one(variables)
        elif kind == "clause":
            model.add_bool_or(
                [
                    x if a > 0 else ~x
                    for x, a in zip(variables, row.coefficients, strict=True)
                ]
            )
        else:
            expr = cp.LinearExpr.weighted_sum(variables, row.coefficients)
            model.add_linear_constraint(expr, row.low, row.high)
    goal = cp.LinearExpr.weighted_sum(xs, p.costs)
    (model.maximize if p.maximize else model.minimize)(goal)
    s = cp.CpSolver()
    s.parameters.num_search_workers = 1
    s.parameters.random_seed = 1
    s.parameters.max_time_in_seconds = ms / 1000
    events = Trace() if trace else None
    setup = perf_counter_ns() - start
    status = s.status_name(s.solve(model, events)).lower()
    sat = status in ("optimal", "feasible")
    values = [s.value(x) for x in xs] if sat else None
    elapsed = perf_counter_ns() - start
    solve = round(s.wall_time * 1e9)
    # An early UNKNOWN may have an unset bound, reported as zero by the API.
    bound = s.best_objective_bound
    known = status != "infeasible" and (sat or bound != 0)
    require(not known or bound.is_integer(), (status, bound))
    require(not sat or s.objective_value.is_integer(), (status, s.objective_value))
    return Result(
        status,
        "native" if native else "matched",
        round(s.objective_value) + p.offset if sat else None,
        round(bound) + p.offset if known else None,
        values,
        setup,
        solve,
        elapsed,
        events.first if events else None,
        events.last if events else None,
        s.num_branches,
        s.num_conflicts,
        len(p.rows),
    )
