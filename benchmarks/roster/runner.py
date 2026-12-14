"""Run serial matched trials or verify a saved run without a solver."""

import argparse
import hashlib
import itertools
import json
import os
import platform
import shutil
import subprocess
import sys
import time
from pathlib import Path

import cases
import opb
from checks import require

HERE = Path(__file__).parent
BINARY = Path("build/roster-bench")
LOCAL = Path("bench/continuum")
SIZES = {
    "slack": (4, 7, 1),
    "tight": (5, 4, 2),
    "scarce": (5, 5, 2),
    "repair": (5, 6, 2),
}
TINY = ("full", "absent", "vacancies", "alternate", "impossible")


def digest(path: Path) -> str:
    """Compute the SHA-256 identity of a saved file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path: Path, value: object) -> None:
    """Write a human-readable JSON artifact."""
    path.write_text(json.dumps(value, indent=2) + "\n")


def _local_inputs(root: Path) -> list[str]:
    names = []
    for name in ("s0_t480", "s1_t480", "obj_s0", "obj_s1"):
        path = LOCAL / f"{name}.opb"
        if path.exists():
            (root / path.name).write_bytes(path.read_bytes())
            names.append(name)
    return names


def _add_pair(
    root: Path,
    jobs: list[dict],
    name: str,
    split: str,
    seed: int,
    cap: int,
    mode: str = "solve",
) -> None:
    arms = ["loki", "cpsat"]
    if len(jobs) // 2 % 2:
        arms.reverse()
    for arm in arms:
        jobs.append(
            {
                "id": f"{len(jobs):04}",
                "name": name,
                "split": split,
                "seed": seed,
                "cap_ms": cap,
                "mode": mode,
                "arm": arm,
                "sha256": digest(root / f"{name}.opb"),
            }
        )


def plan(root: Path, suite: str) -> list[dict]:
    """Freeze trial order and input hashes before timing."""
    jobs = []

    for name in TINY:
        make_input(root, name, cases.generate(name, 0))
        _add_pair(root, jobs, name, "tiny", 1, 1000)
    if suite == "baseline":
        for kind, size in SIZES.items():
            for split, data_seed in [("tune", 17), ("holdout", 83)]:
                name = f"{kind}-{data_seed}"
                make_input(root, name, cases.generate(kind, data_seed, *size))
                _add_pair(root, jobs, name, split, 1, 1000, "first")
                for cap, seed in [(1000, 1), (10000, 1), (60000, 1), (1000, 2)]:
                    _add_pair(root, jobs, name, split, seed, cap)
                if split == "tune":
                    _add_pair(root, jobs, name, split, 1, 1000)
        for name in _local_inputs(root):
            _add_pair(root, jobs, name, "local", 1, 1000)
    tune = {j["sha256"] for j in jobs if j["split"] == "tune"}
    require(
        not any(j["sha256"] in tune for j in jobs if j["split"] == "holdout"),
        "tune and holdout overlap",
    )
    return jobs


def make_input(root: Path, name: str, case: dict) -> None:
    """Save source data and the matched model for both solvers."""
    text, ids = cases.encode(case)
    save(root / f"{name}.json", {"case": case, "assignments": ids})
    (root / f"{name}.opb").write_text(text)


def run(root: Path, job: dict, n: int) -> dict:
    """Measure a single adapter process and retain its raw output."""
    cmd = (
        [str(BINARY)]
        if job["arm"] == "loki"
        else [sys.executable, str(HERE / "cpsat.py")]
    )
    cmd.extend(
        map(
            str,
            [root / (job["name"] + ".opb"), job["cap_ms"], job["seed"], job["mode"], n],
        )
    )
    raw = root / (job["id"] + ".txt")
    with raw.open("w") as out:
        begin = time.perf_counter_ns()
        with subprocess.Popen(  # noqa: S603 - fixed adapters, no shell
            cmd, stdout=out, stderr=subprocess.STDOUT
        ) as child:
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter_ns() - begin
    require(child.returncode == 0, raw)
    return {"process_ms": elapsed / 1e6, "peak_kib": usage.ru_maxrss}


def decode(raw: str) -> tuple[dict, list[dict], list[int] | None, int, int]:
    """Parse statistics, incumbent events, witness and objective bounds."""
    events, bits, result = [], None, None
    for line in raw.splitlines():
        tag, *data = line.split()
        if tag == "event":
            t, cost = map(int, data)
            events.append({"ms": t / 1e6, "cost": cost})
        elif tag == "bits":
            require(bits is None, "duplicate bits")
            bits = list(map(int, data))
        else:
            require(tag == "result" and result is None, line)
            result = data
    (
        status,
        cost,
        bound,
        build,
        solve,
        export,
        first,
        conflicts,
        work,
        lp,
        tries,
        gains,
        repair,
    ) = result
    require(
        status in ("unknown", "optimal", "feasible", "infeasible"), "invalid status"
    )
    require(
        (bits is not None) == (status in ("optimal", "feasible")),
        "status disagrees with witness",
    )
    stats = {
        "status": status,
        "build_ms": int(build) / 1e6,
        "solve_ms": int(solve) / 1e6,
        "export_ms": int(export) / 1e6,
        "first_reported_ms": int(first) / 1e6 if events else None,
        "conflicts": int(conflicts),
        "work": float(work),
    }
    for key, val in zip(
        ["lp_ns", "lns_tries", "lns_gains", "repair_attempts"],
        [lp, tries, gains, repair],
        strict=True,
    ):
        stats[key] = None if val == "-" else int(val)
    return stats, events, bits, int(cost), int(bound)


def _check_synthetic(
    root: Path,
    name: str,
    witness: dict | None,
    score: int | None,
    status: str,
    *,
    proven: bool,
) -> int | None:
    changed = None
    data = json.loads((root / f"{name}.json").read_text())
    case = data["case"]
    text, ids = cases.encode(case)
    require(
        text == (root / f"{name}.opb").read_text()
        and list(map(list, ids)) == data["assignments"],
        "input changed since generation",
    )
    if witness is not None:
        roster = dict.fromkeys(case["slots"])
        for i in witness["true_ids"]:
            slot, person = ids[i - 1]
            require(roster[slot] is None, slot)
            roster[slot] = person
        cases.check(case, roster, score)
        witness["roster"] = roster
        if case["previous"]:
            changed = sum(roster[s] != p for s, p in case["previous"].items())
    if name in TINY:
        best = cases.enumerate_best(case)
        require(proven and best == score, (name, status, best, score))
    return changed


def reconcile(
    root: Path, job: dict, problem: opb.Problem, *, replay: bool
) -> tuple[dict, list[dict]]:
    """Check the raw solver response against its input and saved witness."""
    name, uid = job["name"], job["id"]
    stats, events, bits, cost, bound = decode((root / f"{uid}.txt").read_text())
    status = stats["status"]
    opt = problem[2] is not None
    first = job["mode"] == "first"
    proven = status in ("optimal", "infeasible") or (not opt and status == "feasible")
    cause = "complete" if proven else "first" if first and bits is not None else "limit"
    score = upper = gap = changed = witness = None
    require(
        all(0 <= e["ms"] <= stats["solve_ms"] for e in events),
        "event outside solve interval",
    )
    require(
        all(
            a["ms"] <= b["ms"] and a["cost"] >= b["cost"]
            for a, b in itertools.pairwise(events)
        ),
        "events out of order",
    )
    require(bool(events) == (opt and bits is not None), "missing or unexpected events")
    if bits is not None:
        opb.verify(problem, bits, cost)
        witness = {"true_ids": bits}
        if opt:
            require(events[-1]["cost"] == cost, "final cost differs from last event")
            score, upper = -cost, -bound
            gap = upper - score
            require(gap >= 0 and (status != "optimal" or gap == 0), (score, upper))
    if job["split"] != "local":
        changed = _check_synthetic(root, name, witness, score, status, proven=proven)
    elif proven:
        if opt:
            require(
                score == (479 if name == "obj_s0" else 480), "unexpected local optimum"
            )
        else:
            require(
                (status == "feasible") == (name == "s1_t480"),
                "unexpected target verdict",
            )
    if witness is not None:
        path = root / f"{uid}.json"
        if replay:
            require(
                json.loads(path.read_text()) == witness,
                "saved witness differs from raw result",
            )
        else:
            save(path, witness)
    stats.update(
        score=score,
        upper=upper,
        gap=gap,
        changed=changed,
        cause=cause,
        proof_ms=stats["solve_ms"] if proven else None,
        first_checked_ms=events[0]["ms"]
        if first and events and len(events) == 1
        else None,
        witness_id=uid if witness else None,
    )
    return stats, events


def evaluate(root: Path, jobs: list[dict], *, replay: bool = False) -> list[dict]:
    """Account for every trial and verify the saved summaries on replay."""
    rows, events, errors = [], [], []
    for job in jobs:
        uid = job["id"]
        try:
            path = root / (job["name"] + ".opb")
            require(digest(path) == job["sha256"], "input hash mismatch")
            problem = opb.read(path)
            timing = {} if replay else run(root, job, problem[0])
            stats, log = reconcile(root, job, problem, replay=replay)
            rows.append(job | timing | stats)
            events.extend(dict(id=uid, **e) for e in log)
        except Exception as exc:
            errors.append((uid, repr(exc)))
            rows.append(job | {"status": "error", "error": repr(exc)})
            print(uid, job["name"], job["arm"], repr(exc), flush=True)
        if not replay:
            with (root / "trials.jsonl").open("a") as f:
                print(json.dumps(rows[-1]), file=f)
    if replay:
        saved = [
            json.loads(line)
            for line in (root / "trials.jsonl").read_text().splitlines()
        ]
        for row in saved:
            del row["process_ms"], row["peak_kib"]
        require(
            rows == saved and events == json.loads((root / "events.json").read_text()),
            "replayed summaries or events differ",
        )
    else:
        save(root / "events.json", events)
    require(not errors, errors)
    return rows


def _version(tool: str, *args: str) -> str:
    path = shutil.which(tool)
    if path is None:
        raise FileNotFoundError(tool)
    # Only fixed git and Odin metadata commands are passed by main.
    return subprocess.check_output([path, *args], text=True).strip()  # noqa: S603


def main() -> None:
    """Generate a run or verify an existing directory."""
    parser = argparse.ArgumentParser()
    parser.add_argument("suite", choices=["tiny", "baseline", "replay"])
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    root = args.directory
    cases.self_test()
    require(
        decode("result unknown 0 0 1 1 1 0 0 0 - - - -")[2] is None,
        "unknown trial returned a witness",
    )
    if args.suite == "replay":
        jobs = json.loads((root / "manifest.json").read_text())["jobs"]
        evaluate(root, jobs, replay=True)
        print(f"Verified {len(jobs)} trials")
        return
    import ortools

    root.mkdir(parents=True, exist_ok=False)
    jobs = plan(root, args.suite)
    save(
        root / "manifest.json",
        {
            "commit": _version("git", "rev-parse", "HEAD"),
            "host": platform.uname()._asdict(),
            "cpu": Path("/proc/cpuinfo")
            .read_text()
            .split("model name")[-1]
            .splitlines()[0],
            "python": sys.version,
            "ortools": ortools.__version__,
            "generator": cases.VERSION,
            "odin": _version("odin", "version"),
            "binary": digest(BINARY),
            "sources": {
                p.name: digest(p)
                for p in HERE.glob("*.*")
                if p.suffix in (".odin", ".py")
            },
            "flags": "-o:speed",
            "workers": 1,
            "variant": "matched OPB, default search",
            "policy": "maximize coverage, no invalid results or score losses allowed, "
            "defaults unchanged",
            "jobs": jobs,
        },
    )
    print(root, len(jobs), "trials", flush=True)
    evaluate(root, jobs)
    evaluate(root, jobs, replay=True)
    print("Verified", len(jobs))


if __name__ == "__main__":
    main()
