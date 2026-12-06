"""
Place n queens on an n x n board through libloki.so, then check the board.

No two queens may attack each other. The check doesn't use the model.

    python3 python/examples/nqueens.py [n]
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

from loki import Model, Result


def solve(n: int) -> list[list[bool]] | None:
    """Return the board (True = a queen), or None if n queens can't be placed."""
    with Model() as m:
        # q[r][c]: a queen on row r, column c
        q = [[m.new_bool() for _ in range(n)] for _ in range(n)]

        for i in range(n):
            m.add_exactly_one([q[i][c] for c in range(n)])  # each row
            m.add_exactly_one([q[r][i] for r in range(n)])  # each column

        # At most one queen on each diagonal: same r - c, or same r + c.
        for d in range(-(n - 1), n):
            m.add_at_most_one([q[r][r - d] for r in range(n) if 0 <= r - d < n])
        for d in range(2 * n - 1):
            m.add_at_most_one([q[r][d - r] for r in range(n) if 0 <= d - r < n])

        if m.solve() != Result.SAT:
            return None
        return [[m.value(q[r][c]) for c in range(n)] for r in range(n)]


def check(board: list[list[bool]]) -> bool:
    """
    Check the board using only the queens on it.

    There must be n queens, and no two may share a row, a column or a diagonal.
    It knows nothing about the model.
    """
    n = len(board)
    queens = [(r, c) for r in range(n) for c in range(n) if board[r][c]]
    if len(queens) != n:
        return False
    for i, (r1, c1) in enumerate(queens):
        for r2, c2 in queens[i + 1 :]:
            if r1 == r2 or c1 == c2 or abs(r1 - r2) == abs(c1 - c2):
                return False
    return True


def main() -> int:
    """Place the queens for the board size on the command line (default 8)."""
    try:
        n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    except ValueError:
        n = 0
    if n < 1:
        print("usage: nqueens.py [board size >= 1]", file=sys.stderr)
        return 2
    board = solve(n)
    if board is None:
        print(f"no way to place {n} queens")
        return 1
    if n <= 20:
        for row in board:
            print(" ".join("Q" if q else "." for q in row))
    ok = check(board)
    print("check:", "ok" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
