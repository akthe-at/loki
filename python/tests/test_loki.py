"""
Tests for the Python binding, run against the real libloki.so.

    python3 -m unittest discover -s python/tests
"""

import gc
import itertools
import os
import random
import sys
import unittest
from collections.abc import Callable

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))

import loki  # noqa: E402 (after the sys.path setup)
from loki import IntVar, LokiError, Model, Result  # noqa: E402 (after the sys.path setup)

from examples import nqueens, sudoku  # noqa: E402 (after the sys.path setup)

ERR_LITERAL, ERR_INT_VAR, ERR_ARGUMENT, ERR_OVERFLOW = -2, -6, -7, -8


class Counting:
    """
    Stand in for loki._lib, counting the models made and freed.

    A handle freed twice is counted, not passed on, and a call on a freed
    handle fails the test: doing either for real would crash the test run
    instead of failing a test.
    """

    def __init__(self, lib: object) -> None:
        """Wrap lib."""
        self._lib = lib
        self.made = 0
        self.freed = 0
        self.twice = 0
        self._gone: set[int] = set()

    def __getattr__(self, name: str) -> Callable[..., object]:
        """Return lib's function name, wrapped to count or check it."""
        f = getattr(self._lib, name)
        if name == "loki_model_new":

            def new() -> int:
                self.made += 1
                h = f()
                self._gone.discard(h)  # malloc may hand a freed address out again
                return h

            return new
        if name == "loki_model_free":

            def free(h: int) -> None:
                if h in self._gone:
                    self.twice += 1
                    return
                self._gone.add(h)
                self.freed += 1
                f(h)

            return free

        def checked(h: int, *args: object) -> object:
            if h in self._gone:
                msg = f"{name} called on a freed model"
                raise AssertionError(msg)
            return f(h, *args)

        return checked


# Every test runs with the counting stand-in, so a model freed twice anywhere is
# counted instead of crashing the whole run.
COUNTING = Counting(loki._lib)
loki._lib = COUNTING  # ty: ignore[invalid-assignment] (a stand-in, on purpose)


def tearDownModule() -> None:
    """Fail the run if any model was freed twice."""
    gc.collect()
    if COUNTING.twice:
        msg = f"{COUNTING.twice} models were freed twice"
        raise AssertionError(msg)


def solved[T](answer: T | None) -> T:
    """
    Return answer, failing the test if it's None.

    Unlike assertIsNotNone, this also tells the type checker it isn't None.
    """
    if answer is None:
        msg = "expected a solution, got None"
        raise AssertionError(msg)
    return answer


class TestBasics(unittest.TestCase):
    """Boolean variables, clauses, at-most-one and exactly-one."""

    def test_solves_and_reads_values(self) -> None:
        """Solve a or b, not a; then add not b."""
        with Model() as m:
            a, b = m.new_bool(), m.new_bool()
            self.assertEqual((a, b), (1, 2))
            m.add_clause([a, b])
            m.add_clause([-a])
            self.assertIs(m.solve(), Result.SAT)
            self.assertFalse(m.value(a))
            self.assertTrue(m.value(b))
            self.assertFalse(m.value(-b))
            m.add_clause([-b])
            self.assertIs(m.solve(), Result.UNSAT)

    def test_takes_any_iterable(self) -> None:
        """Accept generators and tuples where a list of literals goes."""
        with Model() as m:
            lits = [m.new_bool() for _ in range(4)]
            m.add_exactly_one(x for x in lits)
            m.add_clause(tuple(lits[:2]))
            self.assertIs(m.solve(), Result.SAT)
            self.assertEqual(sum(m.value(x) for x in lits), 1)

    def test_at_most_one_allows_none(self) -> None:
        """Allow none true under at-most-one, but not under exactly-one."""
        with Model() as m:
            lits = [m.new_bool() for _ in range(3)]
            m.add_at_most_one(lits)
            for x in lits:
                m.add_clause([-x])
            self.assertIs(m.solve(), Result.SAT)
            m.add_exactly_one(lits)
            self.assertIs(m.solve(), Result.UNSAT)


class TestErrors(unittest.TestCase):
    """Errors from the library, and arguments refused before they reach it."""

    def test_library_errors_carry_code_and_message(self) -> None:
        """Raise LokiError with the C code and message, and change nothing."""
        with Model() as m:
            a = m.new_bool()
            m.new_bool()
            with self.assertRaises(LokiError) as e:
                m.add_clause([a, 7])
            self.assertEqual(e.exception.code, ERR_LITERAL)
            self.assertEqual(
                str(e.exception),
                "loki_add_clause: no literal 7 in a model with 2 variables",
            )
            with self.assertRaises(LokiError) as e:
                m.value(a)  # no solution yet
            self.assertEqual(str(e.exception), "loki_value: no solution to read")
            with self.assertRaises(LokiError) as e:
                m.new_int(3, 2)
            self.assertEqual(e.exception.code, ERR_ARGUMENT)
            self.assertEqual(str(e.exception), "loki_new_int: empty domain 3..2")
            with self.assertRaises(LokiError) as e:
                m.add_linear([a], "<=", 0, weights=[2**62])
            self.assertEqual(e.exception.code, ERR_OVERFLOW)
            with self.assertRaises(LokiError) as e:
                m.int_ge(IntVar(5), 1)
            self.assertEqual(e.exception.code, ERR_INT_VAR)
            self.assertIs(m.solve(), Result.SAT)

    def test_numbers_too_big_for_c_are_refused_not_wrapped(self) -> None:
        """Refuse numbers past int32/int64: ctypes would wrap 2**32 + 1 to 1."""
        with Model() as m:
            a = m.new_bool()
            with self.assertRaises(OverflowError):
                m.add_clause([2**32 + 1])
            with self.assertRaises(OverflowError):
                m.add_clause([-(2**31) - 1])
            with self.assertRaises(OverflowError):
                m.add_linear([a], "<=", 2**63)
            with self.assertRaises(OverflowError):
                m.new_int(0, 2**64)
            self.assertIs(m.solve(), Result.SAT)

    def test_wrong_types_are_refused(self) -> None:
        """Refuse bools and floats as literals, and ints as IntVars."""
        with Model() as m:
            a = m.new_bool()
            x = m.new_int(0, 3)
            with self.assertRaises(TypeError):
                m.add_clause([True])
            with self.assertRaises(TypeError):
                m.add_clause([1.0])  # ty: ignore[invalid-argument-type] (on purpose)
            with self.assertRaises(TypeError):
                m.int_ge(0, 1)  # ty: ignore[invalid-argument-type] (on purpose)
            with self.assertRaises(TypeError):
                m.add_int_linear([x, a], "<=", 3)  # ty: ignore[invalid-argument-type]
            with self.assertRaises(ValueError):
                m.add_linear([a], "<", 1)
            with self.assertRaises(ValueError):
                m.add_linear([a], "<=", 1, weights=[1, 2])

    def test_a_closed_model_refuses_calls(self) -> None:
        """Raise ValueError for calls on a closed model."""
        m = Model()
        m.close()
        with self.assertRaises(ValueError):
            m.new_bool()
        with self.assertRaises(ValueError):
            m.solve()


class TestSumsAndIntegers(unittest.TestCase):
    """Sums, integer variables and objectives."""

    def test_linear_against_every_assignment(self) -> None:
        """Check each op of 3a + 2b + 2c against all eight assignments."""
        weights = [3, 2, 2]
        for op, k in [("<=", 3), (">=", 4), ("==", 4), ("==", 6)]:
            for bits in itertools.product([False, True], repeat=3):
                with Model() as m:
                    lits = [m.new_bool() for _ in range(3)]
                    m.add_linear(lits, op, k, weights=weights)
                    for x, on in zip(lits, bits, strict=True):
                        m.add_clause([x if on else -x])
                    s = sum(w for w, on in zip(weights, bits, strict=True) if on)
                    holds = {"<=": s <= k, ">=": s >= k, "==": s == k}[op]
                    want = Result.SAT if holds else Result.UNSAT
                    self.assertIs(m.solve(), want, (op, k, bits))

    def test_van(self) -> None:
        """Load the van: best 23, then 22 once the roof box needs x <= 2."""
        with Model() as m:
            x, y = m.new_int(0, 4), m.new_int(0, 5)
            m.add_int_linear([x, y], "<=", 14, coefs=[3, 2])
            self.assertIs(m.maximize(int_vars=[x, y], coefs=[5, 3]), Result.SAT)
            self.assertEqual(m.objective_value(), 23)
            self.assertEqual((m.int_value(x), m.int_value(y)), (4, 1))

            roof = m.new_bool()
            x_le_2 = m.int_le(x, 2)
            self.assertLess(x_le_2, 0)
            m.add_clause([-roof, x_le_2])
            m.add_linear([roof, x_le_2], ">=", 1)
            self.assertIs(m.maximize(int_vars=[x, y], coefs=[5, 3]), Result.SAT)
            self.assertEqual(m.objective_value(), 22)
            self.assertTrue(m.value(x_le_2))

    def test_int_literals(self) -> None:
        """Pin x to 4..6 but not 5 with the three bound literals."""
        with Model() as m:
            x = m.new_int(0, 10)
            m.add_clause([m.int_ge(x, 4)])
            m.add_clause([m.int_le(x, 6)])
            m.add_clause([-m.int_eq(x, 5)])
            self.assertIs(m.maximize(int_vars=[x]), Result.SAT)
            self.assertEqual(m.objective_value(), 6)
            self.assertIs(m.minimize(int_vars=[x]), Result.SAT)
            self.assertEqual(m.int_value(x), 4)
            self.assertIs(m.solve(), Result.SAT)
            with self.assertRaises(LokiError):
                m.objective_value()  # a plain solve keeps no objective value

    def test_optimize_matches_brute_force(self) -> None:
        """Compare minimize and maximize with enumeration on 60 random models."""
        rng = random.Random(5)  # noqa: S311 (test data, not security)
        for _ in range(60):
            lo = [rng.randint(-2, 1), rng.randint(-1, 1)]
            hi = [lo[0] + rng.randint(0, 3), lo[1] + rng.randint(0, 3)]
            cs = [rng.randint(-3, 3), rng.randint(-3, 3)]
            k = rng.randint(-3, 3)
            op = rng.choice(["<=", ">=", "=="])
            ow = [rng.randint(-4, 4), rng.randint(-4, 4)]
            oc = [rng.randint(-4, 4), rng.randint(-4, 4)]
            maximize = rng.random() < 0.5

            best = None
            for a, b, p, q in itertools.product(
                range(lo[0], hi[0] + 1), range(lo[1], hi[1] + 1), (0, 1), (0, 1)
            ):
                s = cs[0] * a + cs[1] * b
                if not {"<=": s <= k, ">=": s >= k, "==": s == k}[op]:
                    continue
                v = ow[0] * p + ow[1] * q + oc[0] * a + oc[1] * b
                if best is None or (v > best if maximize else v < best):
                    best = v

            with Model() as m:
                xs = [m.new_int(lo[0], hi[0]), m.new_int(lo[1], hi[1])]
                ps = [m.new_bool(), m.new_bool()]
                m.add_int_linear(xs, op, k, coefs=cs)
                f = m.maximize if maximize else m.minimize
                r = f(lits=ps, weights=ow, int_vars=xs, coefs=oc)
                if best is None:
                    self.assertIs(r, Result.UNSAT)
                    continue
                self.assertIs(r, Result.SAT)
                self.assertEqual(m.objective_value(), best)
                got = sum(w * m.value(p) for w, p in zip(ow, ps, strict=True))
                got += sum(c * m.int_value(x) for c, x in zip(oc, xs, strict=True))
                self.assertEqual(got, best)


class TestLifetime(unittest.TestCase):
    """Every model is freed exactly once, however it ends."""

    def test_every_model_is_freed_once(self) -> None:
        """Free on with, close (twice), garbage collection, and an exception."""
        gc.collect()
        made, freed, twice = COUNTING.made, COUNTING.freed, COUNTING.twice
        with Model() as m:
            m.add_clause([m.new_bool()])
            m.solve()
        m2 = Model()
        m2.close()
        m2.close()  # twice is fine: the second does nothing
        m3 = Model()
        m3.new_bool()
        del m3
        gc.collect()
        with self.assertRaises(LokiError), Model() as m4:
            m4.add_clause([5])  # the with block still frees it
        self.assertEqual(COUNTING.made - made, 4)
        self.assertEqual(COUNTING.freed - freed, 4)
        self.assertEqual(COUNTING.twice - twice, 0)


class TestExamples(unittest.TestCase):
    """The example programs and their independent checkers."""

    def test_sudoku(self) -> None:
        """Solve Wikipedia's puzzle; find no solution for two 5s in a row."""
        grid = solved(sudoku.solve(sudoku.PUZZLE))
        self.assertTrue(sudoku.check(grid, sudoku.PUZZLE))
        self.assertEqual(grid[0], [5, 3, 4, 6, 7, 8, 9, 1, 2])
        self.assertIsNone(sudoku.solve("55" + "0" * 79))

    def test_nqueens(self) -> None:
        """Place queens for n = 1..10; n = 2 and 3 have no placement."""
        for n in range(1, 11):
            board = nqueens.solve(n)
            if n in (2, 3):
                self.assertIsNone(board, n)
            else:
                self.assertTrue(nqueens.check(solved(board)), n)

    def test_checkers_reject_bad_answers(self) -> None:
        """Make sure the checkers can fail: break a grid and a board."""
        grid = solved(sudoku.solve(sudoku.PUZZLE))
        grid[0][0], grid[0][1] = grid[0][1], grid[0][0]
        self.assertFalse(sudoku.check(grid, sudoku.PUZZLE))
        board = solved(nqueens.solve(6))
        board[0] = [True] * 6
        self.assertFalse(nqueens.check(board))


if __name__ == "__main__":
    unittest.main()
