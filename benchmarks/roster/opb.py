"""Linear, single-line OPB subset shared by the two benchmark families."""

from pathlib import Path

from checks import require

Expression = list[tuple[int, int, bool]]
Problem = tuple[int, list[tuple[Expression, int]], Expression | None]


def read(path: str | Path) -> Problem:
    """Parse linear constraints and an optional minimization objective."""
    header, *lines = Path(path).read_text().splitlines()
    n, count = map(int, header.split()[2::2])
    rows, goal = [], None
    for line in lines:
        words = line.split()
        require(words[-1] == ";", "missing OPB terminator")
        objective = words[0] == "min:"
        terms = words[1:-1] if objective else words[:-3]
        require(len(terms) % 2 == 0, "incomplete OPB term")
        expr = [
            (int(w), int(x.removeprefix("~x").removeprefix("x")), x.startswith("~"))
            for w, x in zip(terms[::2], terms[1::2], strict=True)
        ]
        if objective:
            require(goal is None, "duplicate objective")
            goal = expr
        else:
            require(words[-3] == ">=", "expected >=")
            rows.append((expr, int(words[-2])))
    require(len(rows) == count, "wrong constraint count")
    return n, rows, goal


def verify(problem: Problem, bits: list[int], cost: int) -> None:
    """Validate variable IDs, all inequalities and the objective value."""
    n, rows, goal = problem
    chosen = set(bits)
    require(
        len(chosen) == len(bits) and all(1 <= i <= n for i in bits),
        "invalid or duplicate variable ID",
    )

    def value(expr: Expression) -> int:
        return sum(w for w, i, neg in expr if (i in chosen) != neg)

    for j, (expr, rhs) in enumerate(rows, 1):
        require(value(expr) >= rhs, f"OPB constraint {j}")
    if goal is not None:
        require(value(goal) == cost, (value(goal), cost))
