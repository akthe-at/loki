"""
Solve a Sudoku through libloki.so, then check the grid independently.

    python3 python/examples/sudoku.py [puzzle]

puzzle is 81 digits, row by row, 0 for an empty cell. The default is the
puzzle from Wikipedia's "Sudoku" article.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

from loki import Model, Result

PUZZLE = (
    "530070000600195000098000060800060003400803001700020006060000280000419005000080079"
)


def solve(puzzle: str) -> list[list[int]] | None:
    """Return the solved grid, or None if the puzzle has no solution."""
    with Model() as m:
        # x[r][c][d]: the cell at row r, column c holds digit d + 1
        x = [[[m.new_bool() for _ in range(9)] for _ in range(9)] for _ in range(9)]

        # Each cell holds exactly one digit.
        for r in range(9):
            for c in range(9):
                m.add_exactly_one(x[r][c])

        # Each digit appears exactly once in each row, column and box.
        for d in range(9):
            for i in range(9):
                m.add_exactly_one([x[i][c][d] for c in range(9)])
                m.add_exactly_one([x[r][i][d] for r in range(9)])
                # box i's top-left cell is (i // 3 * 3, i % 3 * 3)
                m.add_exactly_one(
                    [x[i // 3 * 3 + j // 3][i % 3 * 3 + j % 3][d] for j in range(9)]
                )

        # The givens.
        for i, ch in enumerate(puzzle):
            if ch != "0":
                m.add_clause([x[i // 9][i % 9][int(ch) - 1]])

        if m.solve() != Result.SAT:
            return None
        return [
            [next(d + 1 for d in range(9) if m.value(x[r][c][d])) for c in range(9)]
            for r in range(9)
        ]


def check(grid: list[list[int]], puzzle: str) -> bool:
    """
    Check the grid using only its digits.

    Every given must be kept, and every row, column and box must hold 1-9 once
    each. It knows nothing about the model.
    """
    for i, ch in enumerate(puzzle):
        if ch != "0" and grid[i // 9][i % 9] != int(ch):
            return False
    every = set(range(1, 10))
    for i in range(9):
        row = {grid[i][j] for j in range(9)}
        col = {grid[j][i] for j in range(9)}
        box = {grid[i // 3 * 3 + j // 3][i % 3 * 3 + j % 3] for j in range(9)}
        if row != every or col != every or box != every:
            return False
    return True


def main() -> int:
    """Solve the puzzle given on the command line, or the default one."""
    puzzle = sys.argv[1] if len(sys.argv) > 1 else PUZZLE
    if len(puzzle) != 81 or not puzzle.isdigit():
        print("usage: sudoku.py [81 digits, 0 for empty]", file=sys.stderr)
        return 2
    grid = solve(puzzle)
    if grid is None:
        print("no solution")
        return 1
    for row in grid:
        print(" ".join(map(str, row)))
    ok = check(grid, puzzle)
    print("check:", "ok" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
