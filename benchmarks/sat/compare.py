"""
Reproduce the README's SATLIB comparison from the repository root.

Put gophersat, minisat and the OR-Tools C++ distribution's sat_runner on PATH.
Run scripts/fetch_bench.sh bmc uuf250-1065 qg, then build the Loki CLI with
odin build cmd/loki -o:speed -out:loki. On Linux, pick one available core
with taskset -c 2 python3 benchmarks/sat/compare.py.
"""

import os
import subprocess
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from time import perf_counter

SOLVERS = ("Loki", "CP-SAT", "gophersat", "MiniSat")
RUNS = 10


def inputs(folder: Path) -> dict[str, list[Path]]:
    """Select the original 21 files and remove the UUF end markers for all solvers."""
    bmc = sorted(Path("bench/bmc").glob("*.cnf"))
    if len(bmc) != 13:
        msg = "Expected 13 BMC files in bench/bmc"
        raise ValueError(msg)
    uuf = []
    for i in range(1, 6):
        (src,) = Path("bench/uuf250-1065").rglob(f"uuf250-0{i}.cnf")
        # Some readers treat the zero after SATLIB's end marker as an empty clause.
        path = folder / src.name
        path.write_bytes(src.read_bytes().split(b"%", 1)[0])
        uuf.append(path)
    qg = [Path("bench/qg") / f"{name}.cnf" for name in ("qg2-08", "qg5-13", "qg3-09")]
    return {"bmc": bmc, "uuf250": uuf, "qg": qg}


def answer(solver: str, output: str) -> tuple[bool, set[int]]:
    """Read the SAT status and signed DIMACS literals from each CLI."""
    lines = output.splitlines()
    if solver == "CP-SAT":
        sat = {"status: OPTIMAL": True, "status: INFEASIBLE": False}[lines[0]]
        values = [
            {"0": False, "1": True}[line.split()[1]]
            for line in lines
            if line.startswith("solution: ")
        ]
        return sat, {i if bit else -i for i, bit in enumerate(values, 1)}
    if solver == "MiniSat":
        sat = {"SAT": True, "UNSAT": False}[lines[0]]
        return sat, {int(x) for line in lines[1:] for x in line.split()}
    status = next(line for line in lines if line.startswith("s "))
    sat = {"s SATISFIABLE": True, "s UNSATISFIABLE": False}[status]
    return sat, {
        int(x) for line in lines if line.startswith("v ") for x in line.split()[1:]
    }


def verify(path: Path, solver: str, output: str) -> None:
    """Check known statuses and verify every SAT assignment outside the timer."""
    sat, literals = answer(solver, output)
    expected = path.name.startswith("bmc-") or path.name == "qg2-08.cnf"
    if sat != expected:
        msg = f"{solver} gave the wrong status for {path}"
        raise ValueError(msg)
    if not sat:
        return
    literals.discard(0)
    rows = (
        line.split()
        for line in path.read_bytes().splitlines()
        if line.strip() and not line.startswith(b"c")
    )
    _, _, n, m = next(rows)
    if len(literals) != int(n) or {abs(x) for x in literals} != set(
        range(1, int(n) + 1)
    ):
        msg = f"{solver} returned an invalid assignment for {path}"
        raise ValueError(msg)
    for _ in range(int(m)):
        clause = next(rows)
        if clause[-1] != b"0" or literals.isdisjoint(map(int, clause)):
            msg = f"{solver} failed a clause in {path}"
            raise ValueError(msg)
    if next(rows, None) is not None:
        msg = f"Unexpected extra clause in {path}"
        raise ValueError(msg)


def solve(solver: str, path: Path, response: Path) -> float:
    """Time one process from launch through exit, including input and output."""
    commands = {
        "Loki": ["./loki", "--format", "competition", path],
        "CP-SAT": [
            "sat_runner",
            f"--input={path}",
            "--params=num_workers:1 log_search_progress:false",
            f"--output={response}",
        ],
        "gophersat": ["gophersat", path],
        "MiniSat": ["minisat", "-no-pre", "-verb=0", path, response],
    }
    start = perf_counter()
    result = subprocess.run(  # noqa: S603 - fixed CLI commands
        commands[solver], capture_output=True, timeout=120, check=False
    )
    seconds = perf_counter() - start
    if solver in ("CP-SAT", "MiniSat"):
        if result.returncode not in (10, 20):
            msg = f"{solver} failed on {path}: {result.stderr.decode()}"
            raise RuntimeError(msg)
        output = response.read_text()
    else:
        result.check_returncode()
        output = result.stdout.decode()
    verify(path, solver, output)
    return seconds


def compare(folder: Path) -> None:
    """Rotate solver order and report the median of the complete set totals."""
    groups = inputs(folder)
    totals = {group: {solver: [] for solver in SOLVERS} for group in groups}
    for run in range(RUNS):
        for group, paths in groups.items():
            times = dict.fromkeys(SOLVERS, 0.0)
            for i, path in enumerate(paths):
                first = (run + i) % len(SOLVERS)
                for solver in SOLVERS[first:] + SOLVERS[:first]:
                    response = folder / f"{run}-{path.stem}-{solver}.txt"
                    times[solver] += solve(solver, path, response)
            for solver, seconds in times.items():
                totals[group][solver].append(seconds)
            print(run + 1, group, times, flush=True)
    print("Median seconds per set", *SOLVERS)
    for group, by_solver in totals.items():
        print(group, *(f"{median(times):.1f}" for times in by_solver.values()))


if __name__ == "__main__":
    os.environ.update(GOMAXPROCS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    with TemporaryDirectory() as folder:
        compare(Path(folder))
