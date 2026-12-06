"""
loki for Python: a ctypes binding to libloki.so, loki's C API.

    from loki import Model, Result

    with Model() as m:
        a, b = m.new_bool(), m.new_bool()
        m.add_clause([a, b])
        m.add_clause([-a])
        if m.solve() == Result.SAT:
            print(m.value(a), m.value(b))  # False True

Boolean variables are plain ints, numbered from 1, and -x is the negation of
x, as in DIMACS. Integer variables are IntVar objects, so the two can't be
mixed up. Every error the library reports is raised as a LokiError carrying
the C error code and the library's message.

The library is found at $LOKI_LIBRARY, or else at build/libloki.so next to
this file's parent folder (scripts/test_python.sh builds it).
"""

import ctypes
import enum
import os
from collections.abc import Callable, Iterable
from dataclasses import dataclass

__all__ = ["IntVar", "LokiError", "Model", "Result"]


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


# The comparisons, as the C API numbers them.
_OPS = {"<=": 1, ">=": 2, "==": 3}

_I32 = ctypes.c_int32
_I64 = ctypes.c_int64
_I32P = ctypes.POINTER(ctypes.c_int32)
_I64P = ctypes.POINTER(ctypes.c_int64)
_HANDLE = ctypes.c_void_p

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
    "loki_solve": ([_HANDLE], _I32),
    "loki_minimize": ([_HANDLE, _I32P, _I64P, _I32, _I32P, _I64P, _I32], _I32),
    "loki_maximize": ([_HANDLE, _I32P, _I64P, _I32, _I32P, _I64P, _I32], _I32),
    "loki_value": ([_HANDLE, _I32], _I32),
    "loki_int_value": ([_HANDLE, _I32, _I64P], _I32),
    "loki_objective_value": ([_HANDLE, _I64P], _I32),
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

    # Solving

    def solve(self) -> Result:
        """Solve the model. After SAT, value and int_value read the solution."""
        return Result(self._check(_lib.loki_solve(self._handle())))

    def _optimize(
        self,
        f: Callable[..., int],
        lits: Iterable[int],
        weights: Iterable[int] | None,
        int_vars: Iterable[IntVar],
        coefs: Iterable[int] | None,
    ) -> Result:
        h = self._handle()
        lits = list(lits)
        xs = [_index(x) for x in int_vars]
        code = f(
            h,
            _array32(lits, "literal"),
            _array64(weights, len(lits), "weight"),
            len(lits),
            _array32(xs, "variable"),
            _array64(coefs, len(xs), "coef"),
            len(xs),
        )
        return Result(self._check(code))

    def minimize(
        self,
        lits: Iterable[int] = (),
        weights: Iterable[int] | None = None,
        int_vars: Iterable[IntVar] = (),
        coefs: Iterable[int] | None = None,
    ) -> Result:
        """
        Solve for the smallest objective.

        The objective is the sum of weights over the true lits, plus coefs
        times int_vars (None: 1 each). After SAT, objective_value reads it.
        """
        return self._optimize(_lib.loki_minimize, lits, weights, int_vars, coefs)

    def maximize(
        self,
        lits: Iterable[int] = (),
        weights: Iterable[int] | None = None,
        int_vars: Iterable[IntVar] = (),
        coefs: Iterable[int] | None = None,
    ) -> Result:
        """Solve for the largest objective. See minimize."""
        return self._optimize(_lib.loki_maximize, lits, weights, int_vars, coefs)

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
