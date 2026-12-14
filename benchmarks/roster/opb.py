"""Linear, single-line OPB subset shared by the two benchmark families."""

from pathlib import Path


def read(path):
    header, *lines = Path(path).read_text().splitlines()
    n, count = map(int, header.split()[2::2])
    rows, goal = [], None
    for line in lines:
        words = line.split()
        assert words[-1] == ";"
        objective = words[0] == "min:"
        terms = words[1:-1] if objective else words[:-3]
        assert len(terms) % 2 == 0
        expr = [
            (int(w), int(x.removeprefix("~x").removeprefix("x")), x.startswith("~"))
            for w, x in zip(terms[::2], terms[1::2])
        ]
        if objective:
            assert goal is None
            goal = expr
        else:
            assert words[-3] == ">="
            rows.append((expr, int(words[-2])))
    assert len(rows) == count
    return n, rows, goal


def verify(problem, bits, cost):
    n, rows, goal = problem
    chosen = set(bits)
    assert len(chosen) == len(bits) and all(1 <= i <= n for i in bits)

    def value(expr):
        return sum(w for w, i, neg in expr if (i in chosen) != neg)

    for j, (expr, rhs) in enumerate(rows, 1):
        assert value(expr) >= rhs, f"OPB constraint {j}"
    if goal is not None:
        assert value(goal) == cost, (value(goal), cost)
