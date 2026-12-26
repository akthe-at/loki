"""
Tests for the Python binding, run against the real libloki.so.

    python3 -m unittest discover -s python/tests
"""

import gc
import itertools
import os
import random
import sys
import threading
import time
import unittest
from collections.abc import Callable

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, ".."))

import loki  # noqa: E402 (after the sys.path setup)
from loki import (  # noqa: E402 (after the sys.path setup)
    Goal,
    IntVar,
    LokiError,
    Model,
    Result,
    Stop,
)

from examples import nqueens, sudoku  # noqa: E402 (after the sys.path setup)

ERR_LITERAL, ERR_NO_SOLUTION, ERR_INT_VAR, ERR_ARGUMENT, ERR_OVERFLOW = (
    -2,
    -4,
    -6,
    -7,
    -8,
)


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
        if name.startswith(("loki_stop_", "loki_roster_")):
            return f  # These calls have no model handle.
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


def pigeons(m: Model, n: int, *, escape: bool) -> list[int]:
    """
    Put n + 1 pigeons into n holes, at most one per hole, as pairwise clauses.

    Without escape it is UNSAT and, for n = 12, far too hard to prove. With
    escape each pigeon may be let off instead: the returned "let off"
    literals are the objective, whose optimum, 1, is just as hard to prove.
    """
    off = []
    holes = []
    for _ in range(n + 1):
        row = [m.new_bool() for _ in range(n)]
        holes.append(row)
        if escape:
            off.append(m.new_bool())
            m.add_clause([*row, off[-1]])
        else:
            m.add_clause(row)
    for h in range(n):
        for p, q in itertools.combinations(range(n + 1), 2):
            m.add_clause([-holes[p][h], -holes[q][h]])
    return off


class TestModelingHelpers(unittest.TestCase):
    """Test extrema, absolute value and mixed sums through the C library."""

    def test_extrema_abs_and_weighted_sum(self) -> None:
        """Check negative extrema, absolute value across zero and a mixed sum."""
        with Model() as m:
            x, y = m.new_int(-5, -5), m.new_int(-2, -2)
            largest, smallest = m.new_int(-10, 10), m.new_int(-10, 10)
            signed, magnitude = m.new_int(-3, 3), m.new_int(0, 10)
            worked, off = m.new_bool(), m.new_bool()
            total = m.new_int(0, 30)
            m.add_max_equality(largest, iter([x, y]))
            m.add_min_equality(smallest, [x, y])
            m.add_abs_equality(magnitude, signed)
            m.add_clause([worked])
            m.add_clause([-off])
            m.add_mixed_linear(
                [worked, off], [x, total], "==", 0, weights=[8, 12], coefs=[-2, -1]
            )
            for value in (-3, 0, 3):
                with self.subTest(value=value):
                    self.assertEqual(m.solve([m.int_eq(signed, value)]), Result.SAT)
                    self.assertEqual(m.int_value(largest), -2)
                    self.assertEqual(m.int_value(smallest), -5)
                    self.assertEqual(m.int_value(magnitude), abs(value))
                    self.assertEqual(m.int_value(total), 18)

    def test_validation(self) -> None:
        """Reject invalid arguments and keep the last solution."""
        with Model() as m:
            x, lit = m.new_int(0, 1), m.new_bool()
            bad = IntVar(-1)
            self.assertEqual(m.solve(), Result.SAT)
            for add in (m.add_max_equality, m.add_min_equality):
                with self.assertRaises(LokiError) as err:
                    add(x, [])
                self.assertEqual(err.exception.code, ERR_ARGUMENT)
                with self.assertRaises(LokiError) as err:
                    add(x, [bad])
                self.assertEqual(err.exception.code, ERR_INT_VAR)
            with self.assertRaises(LokiError) as err:
                m.add_abs_equality(bad, x)
            self.assertEqual(err.exception.code, ERR_INT_VAR)
            with self.assertRaises(LokiError) as err:
                m.add_mixed_linear([0], [x], "==", 0)
            self.assertEqual(err.exception.code, ERR_LITERAL)
            with self.assertRaises(LokiError) as err:
                m.add_mixed_linear([lit], [bad], "==", 0)
            self.assertEqual(err.exception.code, ERR_INT_VAR)
            with self.assertRaises(ValueError):
                m.add_mixed_linear([lit], [x], "==", 0, weights=[])
            with self.assertRaises(ValueError):
                m.add_mixed_linear([lit], [x], "==", 0, coefs=[1, 2])
            with self.assertRaises(LokiError) as err:
                m.add_mixed_linear([lit], [x], "==", 0, weights=[2**63 - 1])
            self.assertEqual(err.exception.code, ERR_OVERFLOW)
            self.assertIn(m.int_value(x), (0, 1))

    def test_helpers_inside_rules(self) -> None:
        """Require both conflicting rules to appear in the explanation."""
        for kind in ("max", "min", "abs", "mixed"):
            with self.subTest(kind=kind), Model() as m:
                x, target = m.new_int(0, 0), m.new_int(-2, 2)
                lit = m.new_bool()
                m.add_clause([lit])
                with m.rule("helper"):
                    if kind == "max":
                        m.add_max_equality(target, [x])
                    elif kind == "min":
                        m.add_min_equality(target, [x])
                    elif kind == "abs":
                        m.add_abs_equality(target, x)
                    else:
                        m.add_mixed_linear([lit], [target], "==", 1)
                self.assertEqual(m.solve(), Result.SAT)
                self.assertEqual(m.int_value(target), 0)
                with m.rule("pin"):
                    m.add_int_linear([target], "==", -1 if kind == "min" else 1)
                self.assertEqual(m.solve(), Result.UNSAT)
                self.assertCountEqual(m.broken_rules(), ["helper", "pin"])


class TestGlobalConstraints(unittest.TestCase):
    """Compare both builders with independent sequence predicates."""

    def test_sequence(self) -> None:
        """Check all 81 four-symbol sequences against the no-consecutive-twos rule."""
        edges = [(0, 0, 0), (0, 1, 0), (0, 2, 1), (1, 0, 0), (1, 1, 0)]
        with Model() as m:
            xs = [m.new_int(0, 2) for _ in range(4)]
            m.add_automaton(iter(xs), 2, 0, iter([0, 1]), iter(edges))
            for values in itertools.product(range(3), repeat=4):
                pins = [m.int_eq(x, v) for x, v in zip(xs, values, strict=True)]
                expected = (
                    Result.UNSAT if (2, 2) in itertools.pairwise(values) else Result.SAT
                )
                self.assertEqual(m.solve(pins), expected, values)

    def test_distinct_assignments(self) -> None:
        """Compare 121 assignments, including empty and overfull domains."""
        for n in range(5):
            with Model() as m:
                xs = [m.new_int(-1, 1) for _ in range(n)]
                pins = [{v: m.int_eq(x, v) for v in range(-1, 2)} for x in xs]
                self.assertEqual(m.solve(), Result.SAT)
                m.add_all_different(xs)
                for values in itertools.product(range(-1, 2), repeat=n):
                    assumptions = [p[v] for p, v in zip(pins, values, strict=True)]
                    expected = Result.SAT if len(set(values)) == n else Result.UNSAT
                    self.assertEqual(m.solve(assumptions), expected, values)

    def test_distinct(self) -> None:
        """Repeated variables are infeasible even when a domain is not fixed."""
        with Model() as m:
            x, y = m.new_int(1, 2), m.new_int(1, 2)
            m.add_all_different(iter([x, y]))
            self.assertEqual(m.solve(), Result.SAT)
            self.assertNotEqual(m.int_value(x), m.int_value(y))
            with m.rule("duplicate"):
                m.add_all_different([x, x])
            self.assertEqual(m.solve(), Result.UNSAT)
            self.assertEqual(m.broken_rules(), ["duplicate"])

    def test_paths(self) -> None:
        """Accept any valid path and keep signed 64-bit labels intact."""
        with Model() as m:
            v = -(2**36)
            x = m.new_int(v, v)
            m.add_automaton([x, x], 3, 0, [2, 2], [(0, v, 0), (0, v, 1), (1, v, 2)])
            m.add_automaton([], 1, 0, [0], [])
            self.assertEqual(m.solve(), Result.SAT)
            with m.rule("no path"):
                m.add_automaton([x], 1, 0, [0], [])
            self.assertEqual(m.solve(), Result.UNSAT)
            self.assertEqual(m.broken_rules(), ["no path"])

    def test_validation(self) -> None:
        """Reject malformed arguments before changing the model."""
        with Model() as m:
            x = m.new_int(3, 3)
            self.assertEqual(m.solve(), Result.SAT)
            with self.assertRaises(LokiError):
                m.add_all_different([IntVar(-1)])
            with self.assertRaises(LokiError):
                m.add_automaton([], 1, 0, [0], [(-1, 0, 0)])
            with self.assertRaises(OverflowError):
                m.add_automaton([x], 1, 0, [0], [(0, 2**63, 0)])
            with self.assertRaises(TypeError):
                m.add_automaton([x], 1, 0, [True], [])
            self.assertEqual(m.int_value(x), 3)


class TestLimits(unittest.TestCase):
    """Limits, stop flags, and what is known about the optimum."""

    def test_limits_end_a_solve(self) -> None:
        """Each limit ends a solve too hard to finish with UNKNOWN."""
        with Model() as m:
            pigeons(m, 12, escape=False)
            self.assertEqual(m.solve(max_conflicts=100), Result.UNKNOWN)
            self.assertEqual(m.solve(max_work=0.01), Result.UNKNOWN)
            self.assertEqual(m.solve(time_limit=0.05), Result.UNKNOWN)

    def test_bad_limits_are_refused(self) -> None:
        """Reject invalid limits, options and stop flags."""
        with Model() as m:
            a = m.new_bool()
            for option, solve in (
                ("time_limit", lambda: m.solve(time_limit=-1)),
                ("max_work", lambda: m.solve(max_work=float("nan"))),
                ("max_conflicts", lambda: m.solve(max_conflicts=-1)),
            ):
                with self.subTest(option=option):
                    with self.assertRaises(LokiError) as e:
                        solve()
                    self.assertEqual(e.exception.code, ERR_ARGUMENT)
            with self.assertRaises(ValueError):
                m.minimize([a], profile="fast")
            with self.assertRaises(OverflowError):
                m.minimize([a], seed=-1)
            with self.assertRaises(TypeError):
                m.solve(stop=1)  # ty: ignore[invalid-argument-type] (on purpose)
            closed = Stop()
            closed.close()
            with self.assertRaises(ValueError):
                m.solve(stop=closed)

    def test_stop_from_another_thread(self) -> None:
        """A stop ends an optimization with the best solution so far."""
        with Model() as m, Stop() as stop:
            off = pigeons(m, 12, escape=True)
            threading.Timer(0.1, stop.request).start()
            start = time.monotonic()
            r = m.minimize(off, stop=stop)
            self.assertLess(time.monotonic() - start, 5)
            self.assertEqual(r, Result.SAT)
            self.assertFalse(m.optimal())
            self.assertGreaterEqual(m.objective_value(), 1)
            self.assertLess(m.objective_bound(), m.objective_value())
            # Once set, it stays set.
            self.assertEqual(m.solve(stop=stop), Result.UNKNOWN)

    def test_optimal_and_bound(self) -> None:
        """A finished optimization is proven, with the bound at the optimum."""
        with Model() as m:
            x, y = m.new_int(0, 5), m.new_int(0, 5)
            m.add_int_linear([x, y], ">=", 4)
            for profile in ("default", "coverage", "full_root", "adaptive", "bounds"):
                r = m.minimize(int_vars=[x, y], coefs=[3, 2], profile=profile, seed=5)
                self.assertEqual(r, Result.SAT)
                self.assertEqual(m.objective_value(), 8)
                self.assertTrue(m.optimal())
                self.assertEqual(m.objective_bound(), 8)
            self.assertEqual(m.solve(), Result.SAT)
            with self.assertRaises(LokiError) as e:
                m.optimal()
            self.assertEqual(e.exception.code, ERR_NO_SOLUTION)

    def test_binary_auto_capacities(self) -> None:
        """The two most valuable choices cannot use the same capacity."""
        with Model() as m:
            x = [m.new_bool() for _ in range(6)]
            m.add_exactly_one(x[:3])
            m.add_exactly_one(x[3:])
            for i, load in enumerate([3, 4, 5]):
                m.add_linear([x[i], x[3 + i]], "<=", 5, weights=[load, load])
            r = m.maximize(x, [7, 1, 2, 10, 3, 1], profile="binary_auto")
            self.assertEqual(r, Result.SAT)
            self.assertTrue(m.optimal())
            self.assertEqual((m.objective_value(), m.final_bound()), (12, 12))
            self.assertEqual([i for i, lit in enumerate(x) if m.value(lit)], [2, 3])

    def test_binary_profiles(self) -> None:
        """Reuse a model, reverse the objective and honor early stops."""
        for profile in ("binary_tree", "binary_auto"):
            with self.subTest(profile=profile), Model() as m, Stop() as stop:
                a, b, c = [m.new_bool() for _ in range(3)]
                m.add_clause([a, b])
                m.add_clause([b, c])
                self.assertEqual(
                    m.minimize([a, b, c], [3, 4, 2], profile=profile), Result.SAT
                )
                self.assertTrue(m.optimal())
                self.assertEqual(m.objective_value(), 4)
                self.assertTrue(m.value(b))
                m.add_hint(b)
                self.assertEqual(
                    m.maximize([-a, b, -c], [3, 4, 2], profile=profile), Result.SAT
                )
                self.assertEqual((m.objective_bound(), m.final_bound()), (9, 9))
                stats = m.search_stats()
                self.assertEqual((stats.proven_goals, stats.first_objective), (1, 9))
                self.assertEqual(stats.solutions, 1)
                stop.request()
                self.assertEqual(
                    m.maximize([a], profile=profile, stop=stop), Result.UNKNOWN
                )
                self.assertEqual(m.objective_bound(), 1)
                with m.rule("no b"):
                    m.add_clause([-b])
                self.assertEqual(m.maximize([b], profile=profile), Result.SAT)
                self.assertEqual(m.objective_value(), 0)

    def test_initial_search(self) -> None:
        """The first assignment distinguishes guidance from eventual proof."""
        for mode in ("default", "coefficients", "relaxation", "selective"):
            with self.subTest(mode=mode), Model() as m:
                a, b = m.new_bool(), m.new_bool()
                m.add_exactly_one([a, b])
                result = m.maximize([b], [7], initial_search=mode)
                self.assertEqual(result, Result.SAT)
                self.assertEqual(m.objective_value(), 7)
                stats = m.search_stats()
                self.assertIsInstance(stats, loki.SearchStats)
                self.assertEqual(stats.first_objective, 0 if mode == "default" else 7)
                self.assertEqual(stats.solutions, m.solution_count())
                self.assertEqual(stats.first_solution_time, m.first_solution_time())
                self.assertGreater(stats.first_solution_work, 0)
                self.assertLessEqual(
                    stats.first_solution_work, stats.deterministic_time
                )
                self.assertEqual(stats.proven_goals, 1)
                self.assertEqual(
                    stats.lp_phase_choices > 0, mode in ("relaxation", "selective")
                )
                with self.assertRaises(ValueError):
                    m.minimize([a], initial_search="other")
                self.assertEqual(m.search_stats(), stats)

    def test_bounds_profile(self) -> None:
        """A negated choice with negative rewards has a negative upper bound."""
        with Model() as m:
            a, b, c = m.new_bool(), m.new_bool(), m.new_bool()
            m.add_clause([a, -b, c])
            result = m.maximize([a, -b, c], [-5, -3, -4], profile="bounds")
            self.assertEqual(result, Result.SAT)
            self.assertTrue(m.optimal())
            self.assertEqual(m.objective_value(), -3)
            self.assertEqual(m.objective_bound(), -3)

    def test_partition_profile(self) -> None:
        """Cover both groups before selecting the cheapest alternative."""
        with Model() as m:
            a, b, c, d = [m.new_bool() for _ in range(4)]
            m.add_linear([a, b], "<=", 1)
            m.add_linear([c, d], "<=", 1)
            goals = [Goal([-a, -b, -c, -d]), Goal([b, d])]
            self.assertEqual(m.minimize_lex(goals, profile="partition"), Result.SAT)
            self.assertEqual((m.goal_value(0), m.goal_value(1)), (2, 0))
            self.assertTrue(m.optimal())

    def test_branch_profile(self) -> None:
        """Read the conditional bound and reject it after a model change."""
        with Model() as m:
            a, b, c = [m.new_bool() for _ in range(3)]
            m.add_exactly_one([a, b, c])
            goals = [Goal([a]), Goal([a, b, c], [-9, -2, -5])]
            self.assertEqual(m.minimize_lex(goals, profile="branch"), Result.SAT)
            self.assertEqual((m.objective_bound(), m.final_bound()), (0, -5))
            self.assertTrue(m.optimal())
            m.new_bool()
            with self.assertRaises(LokiError):
                m.final_bound()

    def test_adaptive_profile(self) -> None:
        """Adaptive ranked optimization respects the work limit."""
        with Model() as m:
            a, b = m.new_bool(), m.new_bool()
            m.add_exactly_one([a, b])
            goals = [Goal([b], [-7]), Goal([a])]
            self.assertEqual(
                m.minimize_lex(goals, profile="adaptive", seed=1), Result.SAT
            )
            self.assertEqual(m.search_stats().proven_goals, 2)
            self.assertEqual((m.goal_value(0), m.goal_value(1)), (-7, 0))
            self.assertEqual(
                m.minimize_lex(goals, profile="adaptive", max_work=1e-12),
                Result.UNKNOWN,
            )

    def test_ranked_and_stopped_stats(self) -> None:
        """A stopped optimization replaces the previous report."""
        with Model() as m, Stop() as stop:
            with self.assertRaises(LokiError):
                m.search_stats()
            a, b = m.new_bool(), m.new_bool()
            m.add_exactly_one([a, b])
            result = m.minimize_lex(
                [Goal([b], [-7]), Goal([a])],
                profile="full_root",
                initial_search="relaxation",
            )
            self.assertEqual(result, Result.SAT)
            stats = m.search_stats()
            self.assertEqual(stats.proven_goals, 2)
            self.assertEqual(m.goal_value(0), -7)
            stop.request()
            result = m.minimize([b], initial_search="selective", stop=stop)
            self.assertEqual(result, Result.UNKNOWN)
            stopped = m.search_stats()
            self.assertEqual(stopped.solutions, 0)
            self.assertEqual(stopped.first_solution_time, 0)
            self.assertEqual(stopped.first_solution_work, 0)
            self.assertEqual(stopped.proven_goals, 0)
            self.assertEqual(stats.proven_goals, 2)
            m.solve()
            with self.assertRaises(LokiError):
                m.search_stats()

    def test_first_solution_time_and_count(self) -> None:
        """An optimization reports how soon it found a solution, and how many."""
        with Model() as m:
            for report in (m.first_solution_time, m.solution_count):
                with self.assertRaises(LokiError) as e:
                    report()
                self.assertEqual(e.exception.code, ERR_NO_SOLUTION)
            off = pigeons(m, 5, escape=True)
            start = time.monotonic()
            self.assertEqual(m.minimize(off), Result.SAT)
            elapsed = time.monotonic() - start
            self.assertGreater(m.first_solution_time(), 0)
            self.assertLessEqual(m.first_solution_time(), elapsed)
            self.assertGreaterEqual(m.solution_count(), 1)
            m.new_bool()
            for report in (m.first_solution_time, m.solution_count):
                with self.assertRaises(LokiError) as e:
                    report()
                self.assertEqual(e.exception.code, ERR_NO_SOLUTION)


class TestExplaining(unittest.TestCase):
    """Assumptions, rules and hints."""

    def test_assumptions(self) -> None:
        """Assumptions last one solve; failed names the ones to blame."""
        with Model() as m:
            a, b, c = m.new_bool(), m.new_bool(), m.new_bool()
            m.add_clause([-a, -b])
            self.assertEqual(m.solve([a]), Result.SAT)
            self.assertFalse(m.value(b))
            self.assertEqual(m.solve([a, c, b]), Result.UNSAT)
            self.assertTrue(m.failed(a))
            self.assertTrue(m.failed(b))
            self.assertFalse(m.failed(c))
            self.assertEqual(m.solve(), Result.SAT)
            with self.assertRaises(LokiError):
                m.failed(a)

    def test_rules(self) -> None:
        """broken_rules names the rules that clash."""
        with Model() as m:
            a, b = m.new_bool(), m.new_bool()
            with m.rule("a off") as label:
                m.add_clause([-a])
            self.assertGreater(label, b)
            with m.rule("need a"):
                m.add_linear([a, b], ">=", 2, weights=[2, 1])
            with m.rule("unrelated"):
                m.add_clause([b])
            with self.assertRaises(LokiError), m.rule("outer"), m.rule("nested"):
                pass
            self.assertEqual(m.solve(), Result.UNSAT)
            self.assertEqual(sorted(m.broken_rules()), ["a off", "need a"])

    def test_hints(self) -> None:
        """A whole hinted solution comes back as it is."""
        with Model() as m:
            lits = [m.new_bool() for _ in range(12)]
            x = m.new_int(0, 50)
            want = [lit if i % 2 else -lit for i, lit in enumerate(lits)]
            for lit in want:
                m.add_hint(lit)
            m.add_int_hint(x, 31)
            self.assertEqual(m.solve(), Result.SAT)
            self.assertTrue(all(m.value(lit) for lit in want))
            self.assertEqual(m.int_value(x), 31)
            with self.assertRaises(LokiError):
                m.add_hint(99)


class TestLex(unittest.TestCase):
    """Goals in priority order."""

    def test_minimize_lex(self) -> None:
        """The smallest x + y, then the largest y among those."""
        with Model() as m:
            x, y = m.new_int(0, 9), m.new_int(0, 9)
            m.add_int_linear([x, y], ">=", 10)
            goals = [Goal(int_vars=[x, y]), Goal(int_vars=[y], coefs=[-1])]
            self.assertEqual(m.minimize_lex(goals), Result.SAT)
            self.assertEqual(m.goal_value(0), 10)
            self.assertEqual(m.goal_value(1), -9)
            self.assertEqual((m.int_value(x), m.int_value(y)), (1, 9))
            self.assertTrue(m.optimal())
            with self.assertRaises(LokiError):
                m.goal_value(2)
            with self.assertRaises(LokiError) as e:
                m.minimize_lex([])
            self.assertEqual(e.exception.code, ERR_ARGUMENT)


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
