"""The common model and an independent checker for optimization benchmarks."""

from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
from math import prod
from random import Random

Reference = int | str | None  # exact score, "infeasible", or no reference
Clause = tuple[int | None, tuple[int, ...]]  # None denotes a hard WCNF clause


def require(condition: bool, detail: object) -> None:  # noqa: FBT001
    """Keep checks active under python -O."""
    if not condition:
        raise ValueError(detail)


@dataclass(frozen=True)
class Row:
    """A closed interval on a weighted sum of zero-based variables."""

    ids: tuple[int, ...]
    coefficients: tuple[int, ...]
    low: int
    high: int


def clause(literals: tuple[int, ...]) -> Row:
    """Translate a disjunction of signed one-based literals to a linear row."""
    weights = tuple(1 if lit > 0 else -1 for lit in literals)
    return Row(
        tuple(abs(lit) - 1 for lit in literals),
        weights,
        1 - weights.count(-1),
        weights.count(1),
    )


@dataclass(frozen=True)
class Problem:
    """Booleans followed by any bounded integers. Scores include the offset."""

    name: str
    costs: tuple[int, ...]
    rows: tuple[Row, ...]
    maximize: bool = True
    offset: int = 0
    integers: tuple[tuple[int, int], ...] = ()
    expected: Reference = None
    clauses: tuple[Clause, ...] = ()
    scale: int = 1  # divide scores by this to recover source units

    @property
    def nbool(self) -> int:
        """Count Boolean decisions and auxiliary literals."""
        return len(self.costs) - len(self.integers)

    @property
    def domains(self) -> tuple[tuple[int, int], ...]:
        """Return variable bounds in witness order."""
        return ((0, 1),) * self.nbool + self.integers

    @property
    def digest(self) -> str:
        """Identify the mathematical input separately from the reference."""
        model = (
            self.costs,
            self.rows,
            self.maximize,
            self.offset,
            self.integers,
            self.clauses,
            self.scale,
        )
        return sha256(repr(model).encode()).hexdigest()

    def valid(self, values: tuple[int, ...]) -> bool:
        """Check all input rows without the solvers' normalization or presolve."""
        return all(
            row.low
            <= sum(
                a * values[i] for i, a in zip(row.ids, row.coefficients, strict=True)
            )
            <= row.high
            for row in self.rows
        )

    def score(self, values: tuple[int, ...]) -> int:
        """Check the domain, constraints and objective, including raw WCNF."""
        require(len(values) == len(self.costs), self.name)
        for x, (lo, hi) in zip(values, self.domains, strict=True):
            require(type(x) is int and lo <= x <= hi, (self.name, x, lo, hi))
        require(self.valid(values), (self.name, "violated row"))
        value = self.offset + sum(
            a * x for a, x in zip(self.costs, values, strict=True)
        )
        if self.clauses:
            penalty = 0
            for weight, literals in self.clauses:
                if not any(values[abs(lit) - 1] == (lit > 0) for lit in literals):
                    if weight is None:
                        raise ValueError((self.name, "broken hard clause", literals))
                    penalty += weight
            require(penalty == value, (self.name, "incorrect penalty", penalty, value))
        return value

    def exhaustive(self) -> Reference:
        """Enumerate small inputs, including the full domains of integer variables."""
        if prod(hi - lo + 1 for lo, hi in self.domains) > 65536:
            return None
        scores = (
            self.score(xs)
            for xs in product(*(range(lo, hi + 1) for lo, hi in self.domains))
            if self.valid(xs)
        )
        return (max if self.maximize else min)(scores, default="infeasible")


REGRESSION = ("max2", "maxsat", "hybrid", "bigger", "signed", "wide")


def generated(family: str, seed: int) -> Problem:
    """Rebuild the v0.10.0 Boolean regression cases in the original RNG order."""
    rng = Random(seed)  # noqa: S311 - a reproducible benchmark
    name = f"{family}/{seed}"
    rows = []
    if family in ("signed", "wide"):
        n = 60 if family == "signed" else 75
        costs = [rng.randint(1, 100) * rng.choice((-1, 1)) for _ in range(n)]
        witness = [rng.randint(0, 1) for _ in range(n)]
        while len(rows) < n * 4:
            ids = tuple(rng.sample(range(n), 3))
            weights = tuple(rng.choice((-1, 1)) for _ in ids)
            if any(witness[i] == (a == 1) for i, a in zip(ids, weights, strict=True)):
                rows.append(Row(ids, weights, 1 - weights.count(-1), weights.count(1)))
    else:
        n, m, width = {
            "maxsat": (30, 150, 3),
            "max2": (40, 125, 2),
            "hybrid": (40, 125, 2),
            "bigger": (54, 190, 2),
        }[family]
        costs = [0] * n + [-rng.randint(1, 100) for _ in range(m)]
        for k in range(m):
            ids = (*rng.sample(range(n), width), n + k)
            weights = (*[rng.choice((-1, 1)) for _ in range(width)], 1)
            rows.append(Row(ids, weights, 1 - weights.count(-1), weights.count(1)))
        if family == "hybrid":
            rows.extend(
                Row(tuple(rng.sample(range(n), 2)), (-1, 1), 0, 1) for _ in range(18)
            )
            costs[:n] = [rng.randint(-10, 10) for _ in range(n)]
    return Problem(name, tuple(costs), tuple(rows))


def tiny() -> Iterator[Problem]:
    """One small example of each search path and two infeasibility checks."""
    yield Problem(
        "tiny/sums", (-2, 5, 4, 1), (Row((0, 1, 2), (3, -2, 1), 1, 1),), offset=-17
    )
    yield Problem(
        "tiny/clauses", (3, -1, 2), (clause((1, 2)), clause((-1, 3))), maximize=False
    )
    yield Problem(
        "tiny/packing",
        (1, 2, 3),
        (Row((0, 1), (1, 1), 0, 1), Row((1, 2), (1, 1), 0, 1)),
    )
    yield Problem(
        "tiny/coupled",
        (1, 2, -3, 4),
        (Row((0, 1, 2), (4, -3, 5), 1, 1), Row((1, 2, 3), (2, 5, 3), 5, 5)),
    )
    yield Problem(
        "tiny/mixed",
        (3, 7, 1, -1),
        (Row((0, 1, 2, 3), (3, -2, 1, -1), 0, 0),),
        integers=((-3, 3), (1, 5)),
        offset=13,
    )
    yield Problem("tiny/impossible", (1, 2), (Row((0, 1), (2, 4), 3, 3),))
    yield Problem(
        "tiny/contradiction",
        (1, 2),
        tuple(clause(pair) for pair in product((1, -1), (2, -2))),
    )


def controls() -> Iterator[Problem]:
    """Probe either side of the Boolean LP workspace and the integer fallback."""
    yield from tiny()
    rng = Random(610000)  # noqa: S311
    for n in (127, 128, 129):
        costs = tuple(rng.randint(1, 100) for _ in range(n))
        rows = tuple(
            Row(tuple(range(n)), tuple(rng.randint(1, 60) for _ in range(n)), 0, n * 12)
            for _ in range(2)
        )
        yield Problem(f"variables/{n}", costs, rows)
        yield Problem(f"single-sum/{n}", costs, rows[:1])
    costs = tuple(rng.randint(1, 100) for _ in range(48))
    rows = tuple(
        Row(tuple(rng.sample(range(48), 7)), (1,) * 7, 0, 4) for _ in range(257)
    )
    for count in (255, 256, 257):
        yield Problem(f"rows/{count}", costs, rows[:count])
    for seed in range(610001, 610011):
        rng = Random(seed)  # noqa: S311
        ids = tuple(range(28))
        costs = tuple(rng.randint(1, 100) * rng.choice((-1, 1)) for _ in ids)
        sums = []
        for _ in range(2):
            weights = tuple(rng.randint(1, 30) * rng.choice((-1, 1)) for _ in ids)
            rhs = sum(weights[::2])
            sums.append(Row(ids, weights, rhs, rhs))
        yield Problem(f"coupled/{seed}", costs, tuple(sums))
        yield Problem(
            f"mixed/{seed}",
            (*costs, 5, -2),
            tuple(
                Row((*ids, len(ids) + i), (*row.coefficients, 1), row.low, row.high)
                for i, row in enumerate(sums)
            ),
            integers=((-5, 5), (-5, 5)),
        )


def generated_cases(suite: str) -> Iterable[Problem]:
    """Select the quick smoke test, development controls or the original 120."""
    if suite == "controls":
        return controls()
    if suite == "smoke":
        return [*tiny(), *(generated(f, 510001) for f in REGRESSION)]
    require(suite == "regression", suite)
    return (generated(f, seed) for f in REGRESSION for seed in range(510001, 510021))
