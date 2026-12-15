"""Run serial matched trials or verify a saved run without a solver."""

import argparse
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
import championship
import ed
import neighborhoods
import opb
from cases import digest, make_input, save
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


def coverage_plan(root: Path) -> list[dict]:
    """Pair each Loki configuration with the same external default reference."""
    jobs = []

    def pair(
        name: str,
        variant: str,
        mode: str = "solve",
        cap: int = 1000,
        seed: int = 1,
        hint: str | None = None,
    ) -> None:
        _add_pair(root, jobs, name, variant, seed, cap, mode)
        for job in jobs[-2:]:
            job["variant"] = variant
            if hint:
                job["hint"] = hint
                job["split"] = "profile-hint"

    for kind in ("trace", "choice", "short"):
        make_input(root, kind, cases.fairness_case(kind))
    for kind, variant, mode in itertools.product(
        ("trace", "choice", "short"), ("spread", "targets"), ("solve", "first")
    ):
        pair(kind, variant, mode)
    for kind in ("easy480", "short480"):
        fixed = kind + "-fixed"
        make_input(root, fixed, cases.coverage_case(kind, fixed=True))
        make_input(root, kind, cases.coverage_case(kind))
        pair(fixed, "fixed")
        for variant in ("default", "profile"):
            pair(kind, variant, "first")
            pair(kind, variant)
        source = next(j["id"] for j in jobs[-2:] if j["arm"] == "loki")
        pair(kind, "profile", hint=source)
        for variant in (
            "no-presolve",
            "level-one",
            "capped",
            "no-phase",
            "no-lns",
            "no-repair",
        ):
            pair(kind, variant)
        pair(kind, "profile", seed=2)
        pair(kind, "default", seed=2)
        pair(kind, "default")
        pair(kind, "profile")
    for cap, kind, variant in itertools.product(
        (10000, 60000), ("easy480", "short480"), ("default", "profile")
    ):
        pair(kind, variant, cap=cap)
    return jobs


def plan(root: Path, suite: str) -> list[dict]:
    """Freeze trial order and input hashes before timing."""
    if suite in championship.SUITES:
        return championship.plan(root, suite)
    if suite.startswith("lns-"):
        return neighborhoods.plan(root, suite)
    if suite == "coverage":
        return coverage_plan(root)
    return _original_plan(root, suite)


def _original_plan(root: Path, suite: str) -> list[dict]:
    jobs = []

    for name in TINY:
        make_input(root, name, cases.generate(name, 0))
        _add_pair(root, jobs, name, "tiny", 1, 1000)
    if suite in ("baseline", "synthetic"):
        for kind, size in SIZES.items():
            for split, data_seed in [("tune", 17), ("holdout", 83)]:
                name = f"{kind}-{data_seed}"
                make_input(root, name, cases.generate(kind, data_seed, *size))
                _add_pair(root, jobs, name, split, 1, 1000, "first")
                for cap, seed in [(1000, 1), (10000, 1), (60000, 1), (1000, 2)]:
                    _add_pair(root, jobs, name, split, seed, cap)
                if split == "tune":
                    _add_pair(root, jobs, name, split, 1, 1000)
        for name in _local_inputs(root) if suite == "baseline" else ():
            _add_pair(root, jobs, name, "local", 1, 1000)
    tune = {j["sha256"] for j in jobs if j["split"] == "tune"}
    require(
        not any(j["sha256"] in tune for j in jobs if j["split"] == "holdout"),
        "tune and holdout overlap",
    )
    return jobs


def _hints(root: Path, job: dict) -> Path | None:
    if job["split"] in championship.ED_LOCKS and job["mode"] in (
        "warm",
        "hints",
        "first",
    ):
        return root / (job["name"] + ".hints")
    return None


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
            [
                root / (job["name"] + ".opb"),
                job["cap_ms"] or 1,
                job["seed"],
                job["mode"],
                n,
            ],
        )
    )
    if "variant" in job:
        cmd.append("default" if job["variant"] == "fixed" else job["variant"])
    if "config" in job and job["arm"] == "loki":
        group = job["group"]
        path = root / (job["name"] + "." + group)
        cmd.extend(
            [
                job["profile"],
                "groups" if group else job["config"],
                str(path),
                str(job["work_limit"]),
            ]
        )
    if "strategy" in job:
        aux = root / (job["name"] + ".lex")
        cmd.append(job["strategy"])
        hints = _hints(root, job)
        if job["arm"] == "loki":
            cmd.extend(
                [
                    str(aux) if aux.exists() else "-",
                    "trace" if job["trace"] else hints or "-",
                ]
            )
        elif hints:
            cmd.append(hints)
        elif aux.exists():
            cmd.append(str(aux))
    if "hint" in job:
        selected = set(
            json.loads((root / (job["hint"] + ".json")).read_text())["true_ids"]
        )
        cmd.append("".join("1" if i in selected else "0" for i in range(1, n + 1)))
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


def _details(row: dict, fields: str, data: list[str]) -> None:
    for key, value in zip(fields.split(), data, strict=True):
        numeric = float if key.endswith(("_work", "_fraction")) else int
        row[key] = numeric(value)
    if "selected" in row:
        require(row["released"] <= row["selected"] <= row["pool"], "invalid release")
        require(0 <= row["setup_work"] <= row["work"], "invalid setup")
        require(row["start_ns"] <= row["end_ns"], "round clock")
    if "open" in row:
        require(-1 <= row["open"] <= row["released"], "invalid open domains")
        require(row["positive"] + row["integers"] <= row["released"], "release mix")


def _telemetry(extra: dict, tag: str, data: list[str]) -> None:
    if tag == "meter":
        keys = (
            "restarts propagated presolve_ns presolve_work fixed "
            "setup_ns setup_work root_ns root_work"
        ).split()
        extra.update(
            {
                key: float(v) if key.endswith("work") else int(v)
                for key, v in zip(keys, data, strict=True)
            }
        )
    elif tag == "choice":
        lit, saved, lp = data
        extra.setdefault("choices", []).append(
            [int(lit), saved == "true", lp == "true"]
        )
    elif tag == "counts":
        extra.update(
            zip(
                ("restarts", "propagated", "integer_propagations"),
                map(int, data),
                strict=True,
            )
        )
    elif tag == "stats":
        decisions, build_ns, repair_ns, repair_work, first_work = data
        extra.update(
            decisions=int(decisions),
            lns_build_ns=int(build_ns),
            repair_ns=int(repair_ns),
            repair_work=float(repair_work),
            first_work=float(first_work),
        )
    elif tag == "branches":
        extra["decisions"] = int(data[0])
    elif tag == "account":
        extra.update(
            lp_work=float(data[0]), reused=int(data[1]), main_reused=int(data[2])
        )
    elif tag in ("effort", "domains"):
        fields = (
            "pool selected holds start_work setup_work lp_work next_fraction "
            "start_ns end_ns lp_ns conflicts decisions propagated"
            if tag == "effort"
            else "fixed objective integers positive open overlap "
            "components constraints "
            "propagation reused trace"
        )
        _details(extra["rounds"][-1], fields, data)
    elif tag == "round":
        kind, outcome, local, released, work, setup, *feedback = data
        extra.setdefault("rounds", []).append(
            {
                "kind": kind,
                "result": outcome,
                "local": local == "true",
                "released": int(released),
                "work": float(work),
                "setup_ns": int(setup),
            }
        )
        if feedback:
            goal, fraction, gain = feedback
            extra["rounds"][-1].update(
                goal=int(goal), fraction=float(fraction), gain=int(gain)
            )


def decode(raw: str) -> tuple[dict, list[dict], list[int] | None, int, int]:
    """Parse statistics, incumbent events, witness and objective bounds."""
    events, bits, result = [], None, None
    extra = {}
    for line in raw.splitlines():
        tag, *data = line.split()
        if tag == "event":
            t, cost, *vector = map(int, data)
            events.append({"ms": t / 1e6, "cost": cost})
            if vector:
                fairness, avoid, prefix = vector
                events[-1].update(vector=[cost, fairness, avoid], prefix=prefix)
        elif tag in (
            "effort",
            "domains",
            "account",
            "stats",
            "branches",
            "round",
            "meter",
            "choice",
            "counts",
        ):
            _telemetry(extra, tag, data)
        elif tag == "final_bound":
            extra["final_bound"] = int(data[0])
        elif tag == "prefix":
            extra["proven_goals"] = int(data[0])
        elif tag == "lp":
            keys = (
                "root_calls",
                "root_prunes",
                "phase_choices",
                "root_rows",
                "root_waiting",
            )
            extra.update(zip(keys, map(int, data), strict=True))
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
    return stats | extra, events, bits, int(cost), int(bound)


def _check_synthetic(
    root: Path,
    name: str,
    witness: dict | None,
    score: int | None,
    status: str,
    *,
    proven: bool,
    variant: str | None,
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
        cases.check(case, roster, len(roster) if not case["objectives"] else score)
        if variant:
            witness["report"] = cases.violations(case, roster, variant)
        witness["roster"] = roster
        if case["previous"]:
            changed = sum(roster[s] != p for s, p in case["previous"].items())
    if name in TINY:
        best = cases.enumerate_best(case)
        require(proven and best == score, (name, status, best, score))
    return changed


def _check_vector(
    name: str,
    variant: str,
    stats: dict,
    events: list[dict],
    witness: dict | None,
    *,
    first: bool,
) -> None:
    prefix = stats["proven_goals"]
    require(0 <= prefix <= 3 and (prefix == 3) == (stats["status"] == "optimal"), stats)
    stats["active_goal"] = prefix if prefix < 3 else None
    vectors = cases.enumerate_vectors(cases.fairness_case(name), variant)
    best = min(vectors)
    require(first or prefix == 3, "unproved tiny vector")
    if witness is None:
        require(first and stats["status"] == "unknown", stats)
        return
    score = witness["report"]["vector"]
    stats["vector"] = score
    require(score == events[-1]["vector"] and score[:prefix] == best[:prefix], score)
    for e in events:
        k = e["prefix"]
        require(
            0 <= k <= prefix and e["vector"] in vectors and e["vector"][:k] == best[:k],
            e,
        )
    for a, b in itertools.pairwise(events):
        require(a["vector"] > b["vector"] and a["prefix"] <= b["prefix"], (a, b))


def _check_local(name: str, score: int | None, status: str) -> None:
    if name.startswith("obj_"):
        require(score == (479 if name == "obj_s0" else 480), "unexpected local optimum")
    else:
        require(
            (status == "feasible") == (name == "s1_t480"), "unexpected target verdict"
        )


def _check_480(
    name: str,
    status: str,
    score: int | None,
    upper: int | None,
    *,
    proven: bool,
    opt: bool,
) -> None:
    expected = 479 if name.startswith("short") else 480
    if opt:
        require(
            status != "infeasible" and (score is None or score <= expected <= upper),
            name,
        )
    elif proven:
        require((status == "feasible") == (expected == 480), name)


def _check_search(
    job: dict, stats: dict, events: list, score: int | None, upper: int | None
) -> None:
    name, status = job["name"], stats["status"]
    proven = status in ("optimal", "infeasible")
    if name.endswith("480"):
        _check_480(name, status, score, upper, proven=proven, opt=True)
    stats["first_score"] = -events[0]["cost"] if events else None
    stats["best_ms"] = events[-1]["ms"] if events else None
    stats["gain_ms"] = events[1]["ms"] - events[0]["ms"] if len(events) > 1 else None
    if job["arm"] == "loki":
        rounds = stats.get("rounds", [])
        require(
            len(rounds) == stats["lns_tries"]
            and sum(a["result"] == "Sat" for a in rounds) == stats["lns_gains"],
            "round totals",
        )
        _check_rounds(job, rounds)
        if rounds and "goal" in rounds[0]:
            _check_gains(rounds, events)


def _check_gains(rounds: list[dict], events: list[dict]) -> None:
    """LNS improvements must occur in order among all incumbent changes."""
    require(events, "LNS without an incumbent")
    changes = iter(itertools.pairwise(events))
    for row in rounds:
        k = row["goal"]
        require(0 <= k < len(events[0].get("vector", [0])), "invalid priority")
        if row["result"] != "Sat":
            continue
        for before, after in changes:
            if after.get("prefix", 0) != k:
                continue
            old = before.get("vector", [before["cost"]])
            new = after.get("vector", [after["cost"]])
            if old[k] - new[k] == row["gain"]:
                break
        else:
            msg = "LNS gain missing from incumbent history"
            raise ValueError(msg)


def _check_rounds(job: dict, rounds: list[dict]) -> None:
    allowed = {
        "random": {"Random_Variables"},
        "constraints": {"Random_Constraints"},
        "graph": {"Constraint_Graph"},
        "off": set(),
        "portfolio": {"Random_Variables", "Random_Constraints", "Constraint_Graph"},
    }
    feedback = ("adaptive", "keep", "repeat", "keep-repeat", "last")
    for config in (*feedback, *championship.EXPERIMENTS):
        allowed[config] = allowed["portfolio"]
    kinds = {"Groups"} if job["group"] else allowed[job["config"]]
    previous = 0
    for row in rounds:
        if "goal" in row:
            require(previous <= row["goal"], "priority moved backwards")
            previous = row["goal"]
            require(0 < row["fraction"] <= 1, "invalid neighborhood fraction")
            require(
                row["gain"] >= 0 and (row["gain"] > 0) == (row["result"] == "Sat"),
                "invalid gain",
            )
        require(row["kind"] in kinds, "unexpected selector")
        require(row["result"] in ("Sat", "Unsat", "Unknown"), "unknown outcome")
        require(not row["local"] or row["result"] == "Unsat", "invalid local core")
        require(min(row["released"], row["work"], row["setup_ns"]) >= 0, "round cost")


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
    if job["split"] in championship.ED_LOCKS:
        path = _hints(root, job)
        ed.validate(
            json.loads((root / f"{name}.json").read_text()),
            stats,
            witness,
            score,
            upper,
            hints=list(map(int, path.read_text().split())) if path else None,
        )
    elif job["split"] != "local":
        changed = _check_synthetic(
            root,
            name,
            witness,
            score,
            status,
            proven=proven,
            variant=job.get(
                "variant",
                "default" if "config" in job and not name.endswith("480") else None,
            ),
        )
        if "strategy" in job:
            case = json.loads((root / f"{name}.json").read_text())["case"]
            championship.validate(job, stats, events, witness, case)
            require(
                not stats.get("proven_goals") or not gap,
                "proved primary with nonzero gap",
            )
    elif proven:
        _check_local(name, score, status)
    if "variant" in job:
        stats["first_score"] = -events[0]["cost"] if events else None
        stats["best_ms"] = events[-1]["ms"] if events else None
        if job["variant"] in ("spread", "targets"):
            _check_vector(name, job["variant"], stats, events, witness, first=first)
        else:
            _check_480(name, status, score, upper, proven=proven, opt=opt)
    if "config" in job:
        _check_search(job, stats, events, score, upper)
    _witness(root, uid, witness, replay=replay)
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


def _witness(root: Path, uid: str, witness: dict | None, *, replay: bool) -> None:
    if witness is not None:
        path = root / f"{uid}.json"
        if replay:
            require(
                json.loads(path.read_text()) == witness,
                "saved witness differs from raw result",
            )
        else:
            save(path, witness)


def evaluate(root: Path, jobs: list[dict], *, replay: bool = False) -> list[dict]:
    """Account for every trial and verify the saved summaries on replay."""
    rows, events, errors = [], [], []
    if "strategy" in jobs[0]:
        split = jobs[0]["split"]
        championship.verify_lock(root, split=split)
    previous = None
    for job in jobs:
        uid = job["id"]
        try:
            path = root / (job["name"] + ".opb")
            require(digest(path) == job["sha256"], "input hash mismatch")
            if job.get("group"):
                require(
                    digest(path.with_suffix("." + job["group"])) == job["group_hash"],
                    "group hash mismatch",
                )
            if previous != job["sha256"]:
                problem = opb.read(path)
                previous = job["sha256"]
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
    if "strategy" in jobs[0]:
        import scorecard

        scorecard.check_claims(rows)
        scorecard.check_interventions(rows, events)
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
    parser.add_argument(
        "suite",
        choices=[
            *championship.SUITES,
            "tiny",
            "baseline",
            "synthetic",
            "coverage",
            "replay",
            "lns-tune",
            "lns-matched",
            "lns-coverage",
            "lns-no-repair",
            "lns-root",
            "lns-holdout",
        ],
    )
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
            "championship": championship.version(jobs[0]["split"])
            if args.suite in championship.SUITES
            else None,
            "generator": cases.VERSION,
            "odin": _version("odin", "version"),
            "binary": digest(BINARY),
            "engine": {
                p.name: digest(p)
                for p in Path().glob("*.odin")
                if not p.name.endswith("_test.odin")
            },
            "sources": {
                p.name: digest(p)
                for p in HERE.glob("*.*")
                if p.suffix in (".odin", ".py")
            },
            "flags": "-o:speed -define:LOKI_LNS_PROFILE=true"
            if os.getenv("LOKI_LNS_PROFILE") == "1"
            else "-o:speed",
            "workers": 1,
            "variant": "championship, see entry and profile per job"
            if args.suite in championship.SUITES
            else "matched OPB, see jobs for Loki options and shared objectives"
            if args.suite == "coverage" or args.suite.startswith("lns-")
            else "matched OPB, default search",
            "policy": "minimize the ordered vector, then prefer proof"
            if args.suite in championship.SUITES
            else "maximize matches or coverage, require valid results, "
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
