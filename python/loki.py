"""
loki for Python: a ctypes binding to libloki.so, loki's C API.

    from loki import Model, Result

    with Model() as m:
        a, b = m.new_bool(), m.new_bool()
        m.add_clause([a, b])
        m.add_clause([-a])
        if m.solve() == Result.SAT:
            print(m.value(a), m.value(b))  # False True

Every solve takes limits as keyword arguments (time_limit=2.5, max_work=10,
max_conflicts=..., and for optimizations seed=, profile=, initial_search=), and
stop=Stop() to end it from another thread: ctypes lets go of the GIL while
loki runs. A limit ends an optimization with the best solution so far.

Boolean variables are plain ints, numbered from 1, and -x is the negation of
x, as in DIMACS. Integer variables are IntVar objects, so the two can't be
mixed up. Every error the library reports is raised as a LokiError carrying
the C error code and the library's message.

The library is found at $LOKI_LIBRARY, or else at build/libloki.so next to
this file's parent folder (scripts/test_python.sh builds it).
"""

import contextlib
import ctypes
import enum
import os
from collections.abc import Callable, Generator, Iterable
from dataclasses import dataclass

__all__ = ["Goal", "IntVar", "LokiError", "Model", "Result", "SearchStats", "Stop"]


class Result(enum.IntEnum):
    """What a solve found, with the C API's numbers."""

    UNKNOWN = 0
    SAT = 10
    UNSAT = 20


class LokiError(Exception):
    """An error reported by libloki. code is the C API's LOKI_ERR_* number."""

    def __init__(self, code: int, message: str) -> None:
        """Keep the C error code next to the message."""
        super().__init__(message)
        self.code = code


@dataclass(frozen=True)
class IntVar:
    """An integer variable of a Model. index is its C API number, from 0."""

    index: int


@dataclass(frozen=True)
class Goal:
    """
    One objective for Model.minimize_lex.

    It is the sum of weights over the true lits, plus coefs times int_vars;
    None means 1 each.
    """

    lits: Iterable[int] = ()
    weights: Iterable[int] | None = None
    int_vars: Iterable[IntVar] = ()
    coefs: Iterable[int] | None = None


@dataclass(frozen=True)
class SearchStats:
    """
    One optimization. Times are in wall or deterministic seconds.

    First-solution fields are zero when solutions is zero. first_objective
    is goal 0 in the first solution, in the caller's direction. proven_goals
    counts consecutive proven goals starting at goal 0. Propagations,
    restarts and LP choices count the main solver only.
    """

    first_solution_time: float
    first_solution_work: float
    deterministic_time: float
    first_objective: int
    solutions: int
    proven_goals: int
    conflicts: int
    decisions: int
    propagations: int
    restarts: int
    lp_phase_choices: int
    lns_tries: int
    lns_improvements: int


# The comparisons, as the C API numbers them.
_OPS = {"<=": 1, ">=": 2, "==": 3}

# The optimization profiles, as the C API numbers them.
_PROFILES = {
    "default": 0,
    "coverage": 1,
    "full_root": 2,
    "adaptive": 3,
    "bounds": 4,
    "partition": 5,
    "branch": 6,
    "binary_tree": 7,
    "binary_auto": 8,
}
_INITIAL_SEARCH = {"default": 0, "coefficients": 1, "relaxation": 2, "selective": 3}

_I32 = ctypes.c_int32
_I64 = ctypes.c_int64
_I32P = ctypes.POINTER(ctypes.c_int32)
_I64P = ctypes.POINTER(ctypes.c_int64)
_HANDLE = ctypes.c_void_p
_STOP = ctypes.c_void_p


class _Options(ctypes.Structure):
    """loki_options, field for field."""

    _fields_ = [
        ("size", _I32),
        ("profile", _I32),
        ("time_limit", ctypes.c_double),
        ("max_work", ctypes.c_double),
        ("max_conflicts", _I64),
        ("seed", ctypes.c_uint64),
        ("stop", _STOP),
        ("initial_search", _I32),
    ]


class _SearchStats(ctypes.Structure):
    """loki_search_stats, field for field."""

    _fields_ = [
        ("first_solution_time", ctypes.c_double),
        ("first_solution_work", ctypes.c_double),
        ("deterministic_time", ctypes.c_double),
        ("first_objective", _I64),
        ("solutions", _I64),
        ("proven_goals", _I64),
        ("conflicts", _I64),
        ("decisions", _I64),
        ("propagations", _I64),
        ("restarts", _I64),
        ("lp_phase_choices", _I64),
        ("lns_tries", _I64),
        ("lns_improvements", _I64),
    ]


class _Goal(ctypes.Structure):
    """loki_goal, field for field."""

    _fields_ = [
        ("lits", _I32P),
        ("weights", _I64P),
        ("vars", _I32P),
        ("coefs", _I64P),
        ("n_lits", _I32),
        ("n_vars", _I32),
    ]


_OPTS = ctypes.POINTER(_Options)


class _Transition(ctypes.Structure):
    _fields_ = [("source", _I32), ("value", _I64), ("target", _I32)]


# Every function's argument and result types. Without them ctypes assumes
# every result is a C int (32 bits): a 64-bit pointer would come back cut in
# half.
_SIGNATURES = {
    "loki_model_new": ([], _HANDLE),
    "loki_model_free": ([_HANDLE], None),
    "loki_last_error": ([_HANDLE], ctypes.c_char_p),
    "loki_new_bool": ([_HANDLE], _I32),
    "loki_add_clause": ([_HANDLE, _I32P, _I32], _I32),
    "loki_add_at_most_one": ([_HANDLE, _I32P, _I32], _I32),
    "loki_add_exactly_one": ([_HANDLE, _I32P, _I32], _I32),
    "loki_add_linear": ([_HANDLE, _I32P, _I64P, _I32, _I32, _I64], _I32),
    "loki_new_int": ([_HANDLE, _I64, _I64], _I32),
    "loki_int_ge": ([_HANDLE, _I32, _I64, _I32P], _I32),
    "loki_int_le": ([_HANDLE, _I32, _I64, _I32P], _I32),
    "loki_int_eq": ([_HANDLE, _I32, _I64, _I32P], _I32),
    "loki_add_int_linear": ([_HANDLE, _I32P, _I64P, _I32, _I32, _I64], _I32),
    "loki_add_max_equality": ([_HANDLE, _I32, _I32P, _I32], _I32),
    "loki_add_min_equality": ([_HANDLE, _I32, _I32P, _I32], _I32),
    "loki_add_all_different": ([_HANDLE, _I32P, _I32], _I32),
    "loki_add_automaton": (
        [
            _HANDLE,
            _I32P,
            _I32,
            _I32,
            _I32,
            _I32P,
            _I32,
            ctypes.POINTER(_Transition),
            _I32,
        ],
        _I32,
    ),
    "loki_add_abs_equality": ([_HANDLE, _I32, _I32], _I32),
    "loki_add_mixed_linear": (
        [_HANDLE, _I32P, _I64P, _I32, _I32P, _I64P, _I32, _I32, _I64],
        _I32,
    ),
    "loki_solve": ([_HANDLE], _I32),
    "loki_minimize": ([_HANDLE, _I32P, _I64P, _I32, _I32P, _I64P, _I32], _I32),
    "loki_maximize": ([_HANDLE, _I32P, _I64P, _I32, _I32P, _I64P, _I32], _I32),
    "loki_value": ([_HANDLE, _I32], _I32),
    "loki_int_value": ([_HANDLE, _I32, _I64P], _I32),
    "loki_objective_value": ([_HANDLE, _I64P], _I32),
    "loki_stop_new": ([], _STOP),
    "loki_stop_request": ([_STOP], None),
    "loki_stop_free": ([_STOP], None),
    "loki_solve_assuming": ([_HANDLE, _I32P, _I32, _OPTS], _I32),
    "loki_failed": ([_HANDLE, _I32], _I32),
    "loki_begin_rule": ([_HANDLE, ctypes.c_char_p], _I32),
    "loki_end_rule": ([_HANDLE], _I32),
    "loki_broken_rules": ([_HANDLE], _I32),
    "loki_broken_rule": ([_HANDLE, _I32], ctypes.c_char_p),
    "loki_add_hint": ([_HANDLE, _I32], _I32),
    "loki_add_int_hint": ([_HANDLE, _I32, _I64], _I32),
    "loki_minimize_opts": (
        [_HANDLE, _I32P, _I64P, _I32, _I32P, _I64P, _I32, _OPTS],
        _I32,
    ),
    "loki_maximize_opts": (
        [_HANDLE, _I32P, _I64P, _I32, _I32P, _I64P, _I32, _OPTS],
        _I32,
    ),
    "loki_minimize_lex": ([_HANDLE, ctypes.POINTER(_Goal), _I32, _OPTS], _I32),
    "loki_goal_value": ([_HANDLE, _I32, _I64P], _I32),
    "loki_optimal": ([_HANDLE], _I32),
    "loki_final_bound": ([_HANDLE, _I64P], _I32),
    "loki_objective_bound": ([_HANDLE, _I64P], _I32),
    "loki_first_solution_time": ([_HANDLE, ctypes.POINTER(ctypes.c_double)], _I32),
    "loki_get_search_stats": ([_HANDLE, ctypes.POINTER(_SearchStats), _I32], _I32),
    "loki_solution_count": ([_HANDLE, _I64P], _I32),
}


def _library_path() -> str:
    path = os.environ.get("LOKI_LIBRARY")
    if path:
        return path
    here = os.path.dirname(os.path.abspath(__file__))
    return os.path.join(here, "..", "build", "libloki.so")


def _load() -> ctypes.CDLL:
    lib = ctypes.CDLL(_library_path())
    # Step 1: give every function in _SIGNATURES its argtypes and restype.
    for name, (args, result) in _SIGNATURES.items():
        f = getattr(lib, name)
        f.argtypes = args
        f.restype = result
    return lib


_lib = _load()


# ctypes wraps an int that doesn't fit silently (2**32 + 1 becomes 1), so
# every number is range-checked here before it goes to C.
def _i32(x: int, what: str) -> int:
    if not isinstance(x, int) or isinstance(x, bool):
        msg = f"{what} must be an int, not {type(x).__name__}"
        raise TypeError(msg)
    if not -(2**31) <= x < 2**31:
        msg = f"{what} {x} doesn't fit in an int32"
        raise OverflowError(msg)
    return x


def _i64(x: int, what: str) -> int:
    if not isinstance(x, int) or isinstance(x, bool):
        msg = f"{what} must be an int, not {type(x).__name__}"
        raise TypeError(msg)
    if not -(2**63) <= x < 2**63:
        msg = f"{what} {x} doesn't fit in an int64"
        raise OverflowError(msg)
    return x


def _array32(values: list[int], what: str) -> ctypes.Array:
    return (_I32 * len(values))(*(_i32(v, what) for v in values))


def _array64(values: Iterable[int] | None, n: int, what: str) -> ctypes.Array | None:
    """
    Turn values into a C array, or None (NULL: 1 each) when values is None.

    It must have one entry per term: n of them.
    """
    if values is None:
        return None
    values = list(values)
    if len(values) != n:
        msg = f"{len(values)} {what}s for {n} terms"
        raise ValueError(msg)
    return (_I64 * n)(*(_i64(v, what) for v in values))


def _op(op: str) -> int:
    try:
        return _OPS[op]
    except KeyError:
        msg = f"op must be '<=', '>=' or '==', not {op!r}"
        raise ValueError(msg) from None


def _index(x: IntVar) -> int:
    if not isinstance(x, IntVar):
        msg = f"expected an IntVar, not {type(x).__name__}"
        raise TypeError(msg)
    return x.index


class Stop:
    """
    A flag that stops a solve: pass it as stop= and call request().

    request() may come from any thread, before or during the solve. Once set
    it stays set, so make a new Stop for the next solve. Close it with
    close(), or use it in a with block; it must outlive the solves using it.
    """

    def __init__(self) -> None:
        """Make a flag, not yet set."""
        self._s = _lib.loki_stop_new()
        if not self._s:
            msg = "loki_stop_new returned NULL"
            raise MemoryError(msg)

    def request(self) -> None:
        """Set the flag: a solve using it stops soon after."""
        if not self._s:
            msg = "the stop flag is closed"
            raise ValueError(msg)
        _lib.loki_stop_request(self._s)

    def close(self) -> None:
        """Free the flag. Calling it again does nothing."""
        if self._s:
            _lib.loki_stop_free(self._s)
            self._s = None

    def __enter__(self) -> "Stop":
        """Use the flag in a with block, which closes it at the end."""
        return self

    def __exit__(self, *exc: object) -> None:
        """Close the flag at the end of a with block."""
        self.close()

    def __del__(self) -> None:
        """Free a flag that was never closed."""
        if getattr(self, "_s", None) and _lib is not None:
            self.close()


def _options(
    time_limit: float,
    max_work: float,
    max_conflicts: int,
    seed: int,
    profile: str,
    stop: Stop | None,
    initial_search: str = "default",
) -> _Options:
    """Turn the keyword limits into loki_options; loki checks the numbers."""
    try:
        p = _PROFILES[profile]
    except KeyError:
        msg = f"unknown profile {profile!r}, expected one of {tuple(_PROFILES)}"
        raise ValueError(msg) from None
    try:
        initial = _INITIAL_SEARCH[initial_search]
    except KeyError:
        msg = (
            f"unknown initial_search {initial_search!r}, "
            f"expected one of {tuple(_INITIAL_SEARCH)}"
        )
        raise ValueError(msg) from None
    if not 0 <= seed < 2**64:
        msg = f"seed {seed} doesn't fit in a uint64"
        raise OverflowError(msg)
    if stop is not None and not isinstance(stop, Stop):
        msg = f"stop must be a Stop, not {type(stop).__name__}"
        raise TypeError(msg)
    s = stop._s if stop is not None else None
    if stop is not None and not s:
        msg = "the stop flag is closed"
        raise ValueError(msg)
    return _Options(
        size=ctypes.sizeof(_Options),
        profile=p,
        initial_search=initial,
        time_limit=float(time_limit),
        max_work=float(max_work),
        max_conflicts=_i64(max_conflicts, "max_conflicts"),
        seed=seed,
        stop=s,
    )


class Model:
    """
    A loki model: variables, constraints and the last solution.

    Close it with close(), or use it in a with block. A model that is never
    closed is freed when Python collects it.
    """

    def __init__(self) -> None:
        """Make a new, empty model."""
        self._h = _lib.loki_model_new()
        if not self._h:
            msg = "NULL pointer returned from ctypes as None"
            raise MemoryError(msg)

    def close(self) -> None:
        """Free the model. Calling it again does nothing."""
        if self._h:
            _lib.loki_model_free(self._h)
            self._h = None

    def __enter__(self) -> "Model":
        """Use the model in a with block, which closes it at the end."""
        return self

    def __exit__(self, *exc: object) -> None:
        """Close the model at the end of a with block."""
        self.close()

    def __del__(self) -> None:
        """Free a model that was never closed."""
        # At interpreter exit _lib may already be gone; then the process is
        # ending and the operating system takes the memory back.
        if getattr(self, "_h", None) and _lib is not None:
            self.close()

    def _handle(self) -> int:
        if not self._h:
            msg = "the model is closed"
            raise ValueError(msg)
        return self._h

    def _check(self, code: int) -> int:
        """Return code, or raise a LokiError if it's a negative C API code."""
        if code < 0:
            message = _lib.loki_last_error(self._h).decode()
            raise LokiError(code, message)
        return code

    # Variables

    def new_bool(self) -> int:
        """Add a Boolean variable: its number, which is also its literal."""
        return self._check(_lib.loki_new_bool(self._handle()))

    def new_int(self, lo: int, hi: int) -> IntVar:
        """Add an integer variable that takes one value from lo to hi."""
        h = self._handle()
        code = _lib.loki_new_int(h, _i64(lo, "lo"), _i64(hi, "hi"))
        return IntVar(self._check(code))

    def _int_literal(self, f: Callable[..., int], x: IntVar, v: int) -> int:
        h = self._handle()
        lit = _I32()
        self._check(f(h, _index(x), _i64(v, "value"), ctypes.byref(lit)))
        return lit.value

    def int_ge(self, x: IntVar, v: int) -> int:
        """Return the literal [x >= v]."""
        return self._int_literal(_lib.loki_int_ge, x, v)

    def int_le(self, x: IntVar, v: int) -> int:
        """Return the literal [x <= v]."""
        return self._int_literal(_lib.loki_int_le, x, v)

    def int_eq(self, x: IntVar, v: int) -> int:
        """Return a literal that is true exactly when x == v."""
        return self._int_literal(_lib.loki_int_eq, x, v)

    # Constraints

    def _add_lits(self, f: Callable[..., int], lits: Iterable[int]) -> None:
        h = self._handle()
        lits_list = list(lits)
        self._check(f(h, _array32(lits_list, "literal"), len(lits_list)))

    def add_clause(self, lits: Iterable[int]) -> None:
        """Require at least one of lits to be true."""
        self._add_lits(_lib.loki_add_clause, lits)

    def add_at_most_one(self, lits: Iterable[int]) -> None:
        """Allow at most one of lits to be true."""
        self._add_lits(_lib.loki_add_at_most_one, lits)

    def add_exactly_one(self, lits: Iterable[int]) -> None:
        """Require exactly one of lits to be true."""
        self._add_lits(_lib.loki_add_exactly_one, lits)

    def add_linear(
        self,
        lits: Iterable[int],
        op: str,
        k: int,
        weights: Iterable[int] | None = None,
    ) -> None:
        """
        Require the weights of the true lits to add up to (op) k.

        op is '<=', '>=' or '=='. weights None means 1 each.
        """
        h = self._handle()
        lits = list(lits)
        w = _array64(weights, len(lits), "weight")
        code = _lib.loki_add_linear(
            h, _array32(lits, "literal"), w, len(lits), _op(op), _i64(k, "k")
        )
        self._check(code)

    def add_int_linear(
        self,
        int_vars: Iterable[IntVar],
        op: str,
        k: int,
        coefs: Iterable[int] | None = None,
    ) -> None:
        """
        Require the sum of coefs[i] * int_vars[i] to be (op) k.

        op is '<=', '>=' or '=='. coefs None means 1 each.
        """
        h = self._handle()
        xs = [_index(x) for x in int_vars]
        a = _array64(coefs, len(xs), "coef")
        code = _lib.loki_add_int_linear(
            h, _array32(xs, "variable"), a, len(xs), _op(op), _i64(k, "k")
        )
        self._check(code)

    def _add_extreme_equality(
        self, f: Callable[..., int], target: IntVar, int_vars: Iterable[IntVar]
    ) -> None:
        h = self._handle()
        xs = [_index(x) for x in int_vars]
        self._check(
            f(h, _i32(_index(target), "target"), _array32(xs, "variable"), len(xs))
        )

    def add_max_equality(self, target: IntVar, int_vars: Iterable[IntVar]) -> None:
        """Require target to equal the largest of the nonempty int_vars."""
        self._add_extreme_equality(_lib.loki_add_max_equality, target, int_vars)

    def add_min_equality(self, target: IntVar, int_vars: Iterable[IntVar]) -> None:
        """Require target to equal the smallest of the nonempty int_vars."""
        self._add_extreme_equality(_lib.loki_add_min_equality, target, int_vars)

    def add_all_different(self, int_vars: Iterable[IntVar]) -> None:
        """Require distinct values. Use small domains as each value is enumerated."""
        xs = _array32([_index(x) for x in int_vars], "variable")
        self._check(
            _lib.loki_add_all_different(self._handle(), xs, _i32(len(xs), "length"))
        )

    def add_automaton(
        self,
        int_vars: Iterable[IntVar],
        state_count: int,
        start: int,
        accepting: Iterable[int],
        transitions: Iterable[tuple[int, int, int]],
    ) -> None:
        """
        Require a path from start to an accepting state consuming int_vars in order.

        Each transition is (source, value, destination). States are numbered
        from zero to state_count - 1. An empty input accepts if start is accepting.
        """
        xs = _array32([_index(x) for x in int_vars], "variable")
        finals = _array32(list(accepting), "accepting state")
        edges = [
            _Transition(
                _i32(src, "source"), _i64(value, "value"), _i32(dst, "destination")
            )
            for src, value, dst in transitions
        ]
        self._check(
            _lib.loki_add_automaton(
                self._handle(),
                xs,
                _i32(len(xs), "length"),
                _i32(state_count, "state count"),
                _i32(start, "start"),
                finals,
                _i32(len(finals), "accepting count"),
                (_Transition * len(edges))(*edges),
                _i32(len(edges), "transition count"),
            )
        )

    def add_abs_equality(self, target: IntVar, x: IntVar) -> None:
        """Require target to equal the absolute value of x."""
        self._check(
            _lib.loki_add_abs_equality(
                self._handle(),
                _i32(_index(target), "target"),
                _i32(_index(x), "variable"),
            )
        )

    def add_mixed_linear(
        self,
        lits: Iterable[int],
        int_vars: Iterable[IntVar],
        op: str,
        k: int,
        weights: Iterable[int] | None = None,
        coefs: Iterable[int] | None = None,
    ) -> None:
        """
        Compare the weights of true lits plus the sum of coefs[i] * int_vars[i] with k.

        op is '<=', '>=' or '=='. None for weights or coefs means 1 each.
        """
        h = self._handle()
        lits = list(lits)
        xs = [_index(x) for x in int_vars]
        w = _array64(weights, len(lits), "weight")
        a = _array64(coefs, len(xs), "coef")
        self._check(
            _lib.loki_add_mixed_linear(
                h,
                _array32(lits, "literal"),
                w,
                len(lits),
                _array32(xs, "variable"),
                a,
                len(xs),
                _op(op),
                _i64(k, "k"),
            )
        )

    # Solving

    def solve(
        self,
        assumptions: Iterable[int] = (),
        *,
        time_limit: float = 0,
        max_work: float = 0,
        max_conflicts: int = 0,
        stop: Stop | None = None,
    ) -> Result:
        """
        Solve the model, with the assumptions held true for this solve only.

        After SAT, value and int_value read the solution; after UNSAT,
        failed and broken_rules say what to blame. A limit or stop ends it
        with UNKNOWN. While the model is unchanged the solver is kept, so
        what it learned carries over to the next solve.
        """
        h = self._handle()
        lits = list(assumptions)
        o = _options(time_limit, max_work, max_conflicts, 0, "default", stop)
        code = _lib.loki_solve_assuming(
            h, _array32(lits, "literal"), len(lits), ctypes.byref(o)
        )
        return Result(self._check(code))

    def failed(self, lit: int) -> bool:
        """Return whether the last solve, which said UNSAT, blames assumption lit."""
        code = _lib.loki_failed(self._handle(), _i32(lit, "literal"))
        return self._check(code) == 1

    # Rules

    @contextlib.contextmanager
    def rule(self, name: str) -> Generator[int, None, None]:
        """
        Make the constraints added in the with block a rule called name.

        It yields the rule's label, a literal. Every solve holds every rule;
        when one says UNSAT, broken_rules names the rules that clash.
        """
        h = self._handle()
        label = self._check(_lib.loki_begin_rule(h, name.encode()))
        try:
            yield label
        finally:
            self._check(_lib.loki_end_rule(h))

    def broken_rules(self) -> list[str]:
        """Return the names of the rules the last solve, which said UNSAT, blames."""
        h = self._handle()
        n = self._check(_lib.loki_broken_rules(h))
        return [_lib.loki_broken_rule(h, i).decode() for i in range(n)]

    # Hints

    def add_hint(self, lit: int) -> None:
        """Suggest making lit true: solves try it first, but needn't keep it."""
        self._check(_lib.loki_add_hint(self._handle(), _i32(lit, "literal")))

    def add_int_hint(self, x: IntVar, value: int) -> None:
        """Suggest value for x. See add_hint."""
        h = self._handle()
        self._check(_lib.loki_add_int_hint(h, _index(x), _i64(value, "value")))

    # Optimizing

    def _optimize(
        self,
        f: Callable[..., int],
        goal: Goal,
        o: _Options,
    ) -> Result:
        h = self._handle()
        lits = list(goal.lits)
        xs = [_index(x) for x in goal.int_vars]
        code = f(
            h,
            _array32(lits, "literal"),
            _array64(goal.weights, len(lits), "weight"),
            len(lits),
            _array32(xs, "variable"),
            _array64(goal.coefs, len(xs), "coef"),
            len(xs),
            ctypes.byref(o),
        )
        return Result(self._check(code))

    def minimize(
        self,
        lits: Iterable[int] = (),
        weights: Iterable[int] | None = None,
        int_vars: Iterable[IntVar] = (),
        coefs: Iterable[int] | None = None,
        *,
        time_limit: float = 0,
        max_work: float = 0,
        max_conflicts: int = 0,
        seed: int = 0,
        profile: str = "default",
        initial_search: str = "default",
        stop: Stop | None = None,
    ) -> Result:
        """
        Solve for the smallest objective.

        The objective is the sum of weights over the true lits, plus coefs
        times int_vars (None: 1 each). After SAT, objective_value reads it,
        optimal says whether it's proven and objective_bound how low it
        could go. A limit or stop ends it with SAT and the best solution so
        far, or UNKNOWN if none was found.

        profile is "default", "coverage", "full_root" (presolve and a full
        root LP), "adaptive" (short neighborhoods on the final priority,
        selective initial search for one goal, full root and relaxation
        guidance for multiple goals), "bounds" (adaptive with stronger LP
        bounds for weighted Boolean and ranked goals), "partition" (bounds
        plus a probe of disjoint choices on the first ranked priority) or
        "branch" (partition plus LP branching on a weighted final Boolean goal).
        "binary_tree" uses integer slack branching on small Boolean models.
        "binary_auto" selects dynamic programming, capacity bounds, SAT search
        or LP branching. Both use ordinary search for unsupported models, work or
        conflict limits, multiple goals and explicit initial guidance.
        Non-default initial_search
        overrides the initial guidance. initial_search is "default",
        "coefficients" (objective phases and Boolean priority),
        "relaxation" (initial LP phases) or
        "selective" (conditional LP phases). Coverage keeps its persistent
        LP guidance.
        """
        o = _options(
            time_limit, max_work, max_conflicts, seed, profile, stop, initial_search
        )
        goal = Goal(lits, weights, int_vars, coefs)
        return self._optimize(_lib.loki_minimize_opts, goal, o)

    def maximize(
        self,
        lits: Iterable[int] = (),
        weights: Iterable[int] | None = None,
        int_vars: Iterable[IntVar] = (),
        coefs: Iterable[int] | None = None,
        *,
        time_limit: float = 0,
        max_work: float = 0,
        max_conflicts: int = 0,
        seed: int = 0,
        profile: str = "default",
        initial_search: str = "default",
        stop: Stop | None = None,
    ) -> Result:
        """Solve for the largest objective. See minimize."""
        o = _options(
            time_limit, max_work, max_conflicts, seed, profile, stop, initial_search
        )
        goal = Goal(lits, weights, int_vars, coefs)
        return self._optimize(_lib.loki_maximize_opts, goal, o)

    def minimize_lex(
        self,
        goals: Iterable[Goal],
        *,
        time_limit: float = 0,
        max_work: float = 0,
        max_conflicts: int = 0,
        seed: int = 0,
        profile: str = "default",
        initial_search: str = "default",
        stop: Stop | None = None,
    ) -> Result:
        """
        Minimize goals in priority order: the first, then the next among the best.

        To maximize a goal, negate its weights and coefs. goal_value reads
        each goal's value. Limits as for minimize.
        """
        h = self._handle()
        o = _options(
            time_limit, max_work, max_conflicts, seed, profile, stop, initial_search
        )
        goals = list(goals)
        arrays = []  # the C arrays, kept alive until the call returns
        c_goals = (_Goal * len(goals))()
        for g, c in zip(goals, c_goals, strict=True):
            lits = list(g.lits)
            xs = [_index(x) for x in g.int_vars]
            parts = (
                _array32(lits, "literal"),
                _array64(g.weights, len(lits), "weight"),
                _array32(xs, "variable"),
                _array64(g.coefs, len(xs), "coef"),
            )
            arrays.append(parts)
            c.lits, c.weights, c.vars, c.coefs = (
                ctypes.cast(a, t) if a is not None else None
                for a, t in zip(parts, (_I32P, _I64P, _I32P, _I64P), strict=True)
            )
            c.n_lits, c.n_vars = len(lits), len(xs)
        code = _lib.loki_minimize_lex(h, c_goals, len(goals), ctypes.byref(o))
        return Result(self._check(code))

    # Reading the solution

    def value(self, lit: int) -> bool:
        """Return whether lit is true in the last solution."""
        code = _lib.loki_value(self._handle(), _i32(lit, "literal"))
        return self._check(code) == 1

    def int_value(self, x: IntVar) -> int:
        """Return x's value in the last solution."""
        h = self._handle()
        out = _I64()
        self._check(_lib.loki_int_value(h, _index(x), ctypes.byref(out)))
        return out.value

    def objective_value(self) -> int:
        """Return the objective of the last solution from minimize or maximize."""
        h = self._handle()
        out = _I64()
        self._check(_lib.loki_objective_value(h, ctypes.byref(out)))
        return out.value

    def goal_value(self, k: int) -> int:
        """Return goal k's value in the last solution from minimize_lex."""
        h = self._handle()
        out = _I64()
        self._check(_lib.loki_goal_value(h, _i32(k, "goal"), ctypes.byref(out)))
        return out.value

    def optimal(self) -> bool:
        """Return whether the last solution's objective is proven the best."""
        return self._check(_lib.loki_optimal(self._handle())) == 1

    def objective_bound(self) -> int:
        """Return the best objective any solution could have (see minimize)."""
        h = self._handle()
        out = _I64()
        self._check(_lib.loki_objective_bound(h, ctypes.byref(out)))
        return out.value

    def final_bound(self) -> int:
        """Return the last ranked cost's lower bound once earlier goals are proved."""
        h = self._handle()
        out = _I64()
        self._check(_lib.loki_final_bound(h, ctypes.byref(out)))
        return out.value

    def search_stats(self) -> SearchStats:
        """
        Return a snapshot after optimization, including UNSAT and UNKNOWN.

        A plain solve or a model change that drops results clears the report.
        """
        h = self._handle()
        out = _SearchStats()
        self._check(
            _lib.loki_get_search_stats(h, ctypes.byref(out), ctypes.sizeof(out))
        )
        return SearchStats(
            first_solution_time=out.first_solution_time,
            first_solution_work=out.first_solution_work,
            deterministic_time=out.deterministic_time,
            first_objective=out.first_objective,
            solutions=out.solutions,
            proven_goals=out.proven_goals,
            conflicts=out.conflicts,
            decisions=out.decisions,
            propagations=out.propagations,
            restarts=out.restarts,
            lp_phase_choices=out.lp_phase_choices,
            lns_tries=out.lns_tries,
            lns_improvements=out.lns_improvements,
        )

    def first_solution_time(self) -> float:
        """
        Return the seconds the last optimization took to find a solution.

        Counted from when the solver started on it (presolve included,
        checking the arguments not); there after minimize, maximize or
        minimize_lex returned SAT.
        """
        h = self._handle()
        out = ctypes.c_double()
        self._check(_lib.loki_first_solution_time(h, ctypes.byref(out)))
        return out.value

    def solution_count(self) -> int:
        """
        Return how many solutions the last optimization found (at least 1).

        Each was better than the one before.
        """
        h = self._handle()
        out = _I64()
        self._check(_lib.loki_solution_count(h, ctypes.byref(out)))
        return out.value
