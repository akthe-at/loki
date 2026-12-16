"""Cross-check proofs and report comparable championship blocks."""

import json
from collections import defaultdict
from itertools import pairwise
from pathlib import Path

import championship
import ed
from checks import require


def _vector(row: dict) -> list:
    if row["score"] is None:
        return []
    return row.get("vector", [-row["score"]])


def _rank(row: dict) -> tuple:
    """Order complete vectors before considering proof, even for negative rewards."""
    return (
        row["witness_id"] is not None,
        tuple(-x for x in _vector(row)),
        row["mode"] != "first" and row["cause"] == "complete",
    )


def _reference(rows: list[dict]) -> int | None:
    witnesses = [r for r in rows if r["witness_id"] is not None]
    if not witnesses:
        return None
    best = min(map(_vector, witnesses))
    for row in rows:
        require(row["status"] != "infeasible", ("contradiction", row["name"]))
        if row["upper"] is not None:
            require(-row["upper"] <= best[0], ("bound", row["id"]))
        k = row.get("proven_goals", int(row["status"] == "optimal"))
        if "final_bound" in row:
            require(
                k >= len(best) - 1 and row["final_bound"] <= best[-1],
                ("invalid final bound", row["id"]),
            )
            if k == len(best):
                require(row["final_bound"] == best[-1], "unmatched final proof")
        require(_vector(row)[:k] == best[:k], ("prefix", row["id"]))
    return min((r["upper"] for r in witnesses if r["upper"] is not None), default=None)


def check_claims(rows: list[dict]) -> dict:
    """Reject contradictory proofs before reporting or accepting replay."""
    _check_bound_stops(rows)
    groups = defaultdict(list)
    for r in rows:
        name = r["name"].replace("permuted-", "balanced-").removesuffix("-twin")
        groups[name.removesuffix("-ordinary")].append(r)
    bounds = {}
    for group in groups.values():
        bound = _reference(group)
        bounds.update({r["name"]: bound for r in group})
    if any(r.get("config") == "last" for r in rows) and not any(
        r.get("config") in championship.EXPERIMENTS for r in rows
    ):
        _check_priority_scope(rows)
    return bounds


def _paired_start(row: dict) -> bool:
    return (
        row.get("config") == "adaptive" or row.get("family") == "ed-points"
    ) and bool(row["work_limit"])


def _check_bound_stops(rows: list[dict]) -> None:
    """Pair deterministic stop-at-first runs with their full searches."""
    pairs = defaultdict(dict)
    for r in rows:
        if _paired_start(r):
            key = r["name"], r["entry"], r["seed"], r["work_limit"]
            mode = "solve" if r["mode"] in ("hints", "warm") else r["mode"]
            require(mode not in pairs[key], ("duplicate stop", key))
            pairs[key][mode] = r
    for key, pair in pairs.items():
        require(pair.keys() == {"first", "solve"}, ("missing stop", key))
        first, full = pair["first"], pair["solve"]
        for field in ("sha256", "first_work", "first_score"):
            require(first[field] == full[field], ("different start", key, field))
        if first["score"] is not None:
            require(first["score"] == full["first_score"], ("late stop", key))
            require(full["upper"] <= first["upper"], ("weaker bound", key))


def annotate(rows: list[dict], events: list[dict]) -> None:
    """Apply a retrospective reference across equivalent encodings."""
    bounds = check_claims(rows)
    history = defaultdict(list)
    for e in events:
        history[e["id"]].append(e)
    baselines = {r["block"]: _vector(r) for r in rows if r.get("config") == "last"}
    for r in rows:
        target = baselines.get(r.get("block"))
        if target:
            r["at_last_ms"] = next(
                (
                    e["ms"]
                    for e in history[r["id"]]
                    if e.get("vector", [e["cost"]]) <= target
                ),
                None,
            )
        log = history[r["id"]]
        ed.annotate(r, log)
        if len(log) > 1:
            r["first_gain_ms"] = log[1]["ms"]
        if r.get("lp_work") is not None:
            _effort(r)
            if log and not r["repair_attempts"]:
                _main_gains(r, log)
        bound = bounds[r["name"]]
        if bound is None or not log:
            continue
        r["reference_upper"] = bound
        r["initial_gap"] = bound - r["first_score"]
        r["initial_vector"] = log[0].get("vector", [-r["first_score"]])
        for tol in (0, 1):
            r[f"within_{tol}_ms"] = next(
                (e["ms"] for e in log if -e["cost"] >= bound - tol), None
            )


def _main_gains(r: dict, log: list[dict]) -> None:
    """Subtract local gains from changes at the same active priority."""
    count = [0] * len(_vector(r))
    gain = count.copy()
    for before, after in pairwise(log):
        k = after.get("prefix", 0)
        old = before.get("vector", [before["cost"]])
        new = after.get("vector", [after["cost"]])
        count[k] += 1
        gain[k] += old[k] - new[k]
    for a in r.get("rounds", []):
        if a["result"] == "Sat":
            count[a["goal"]] -= 1
            gain[a["goal"]] -= a["gain"]
    require(min(count + gain) >= 0, ("negative main gains", r["id"]))
    r["main_improvements"] = count
    r["main_gain"] = gain


def _effort(r: dict) -> None:
    """Report effort on the last goal separately from the whole solve."""
    rounds = r.get("rounds", [])
    r["lns_work"] = sum(a["work"] for a in rounds)
    r["main_work"] = r["work"] - r["lns_work"] - r["repair_work"] - r["presolve_work"]
    goal = 2 if "vector" in r else 0
    attempts = [a for a in rounds if a["goal"] == goal]
    if not attempts:
        return
    r["initial_fraction"] = attempts[0]["fraction"]
    r["end_fraction"] = attempts[-1]["next_fraction"]
    r["streak"] = streak = 0
    r["before_work"] = r["after_work"] = 0
    for a in attempts:
        streak = streak + 1 if a["result"] == "Unknown" else 0
        r["streak"] = max(r["streak"], streak)
        if "first_lns_ms" in r:
            r["after_work"] += a["work"]
            continue
        r["before_work"] += a["work"]
        if a["result"] == "Sat":
            r["first_lns_ms"] = a["end_ns"] / 1e6
            r["first_lns_work"] = a["start_work"] + a["work"]
            r["after_ms"] = r["solve_ms"] - r["first_lns_ms"]


def _paired(runs: list, ref: dict, entry: str) -> str:
    pairs = [
        (_rank(r), _rank(ref[r["block"], entry]))
        for r in runs
        if (r["block"], entry) in ref
    ]
    if not pairs:
        return "—"
    return "/".join(
        str(sum((a > b) - (a < b) == v for a, b in pairs)) for v in (1, 0, -1)
    )


def _cell(value: object) -> str:
    return (
        "—"
        if value is None
        else f"{value:.5g}"
        if isinstance(value, float)
        else str(value)
    )


def _before_feedback(row: dict, first_goal: int = 0) -> list:
    """Exclude clocks and the successful round's own feedback charge."""
    prefix = []
    for a in row.get("rounds", []):
        record = a.copy()
        for key in list(record):
            if key.endswith("_ns") or key == "next_fraction":
                del record[key]
        prefix.append(record)
        if a["result"] == "Sat" and a.get("goal", 0) >= first_goal:
            del record["work"]
            break
    return prefix


def _check_priority_scope(rows: list[dict]) -> None:
    """Check that work-limited runs preserve search on earlier goals."""
    by_arm = {(r["block"], r["config"]): r for r in rows}
    for row in rows:
        if row["config"] != "last" or not row["work_limit"]:
            continue
        base = by_arm[row["block"], "portfolio"]
        last = len(_vector(row)) - 1
        require(last >= 0, "missing scoped witness")
        require(
            _before_feedback(row, last) == _before_feedback(base, last),
            ("premature feedback", row["name"], row["seed"]),
        )
        require(
            _vector(row)[:last] == _vector(base)[:last]
            and min(last, row.get("proven_goals", 0))
            == min(last, base.get("proven_goals", 0)),
            "earlier priorities changed",
        )
        # A single objective must match unrestricted feedback throughout.
        # Without an eligible improvement, the portfolio must match throughout.
        if last == 0:
            base = by_arm[row["block"], "keep-repeat"]
        elif any(
            a["goal"] == last and a["result"] == "Sat" for a in row.get("rounds", [])
        ):
            continue
        keys = ("work", "decisions", "conflicts", "status", "score", "vector", "upper")
        require(
            all(base.get(k) == row.get(k) for k in keys)
            and _before_feedback(base, last + 1) == _before_feedback(row, last + 1),
            "unexpected change in equivalent searches",
        )


def _prefix(row: dict, goal: int, *, halve: bool) -> list:
    result = []
    for a in row.get("rounds", []):
        if a["goal"] == goal and not halve:
            result.append((a["kind"], a["start_work"], a.get("trace")))
            break
        result.append(
            {
                k: v
                for k, v in a.items()
                if not k.endswith("_ns") and k != "next_fraction"
            }
        )
        if a["goal"] == goal and a["result"] == "Unknown":
            break
    return result


def _check_partition_starts(rows: list[dict], history: dict) -> None:
    """Require an identical first incumbent before the probe."""
    branch = any(r.get("entry") == "branch/adaptive" for r in rows)
    reference = "partition/adaptive" if branch else "bounds/adaptive"
    candidate = "branch/adaptive" if branch else "partition/adaptive"
    base = {r["block"]: r for r in rows if r.get("entry") == reference}
    for r in rows:
        if r.get("entry") != candidate or not r["work_limit"]:
            continue
        other = base[r["block"]]
        for field in ("sha256", "mode", "work_limit", "seed", "first_work"):
            require(r[field] == other[field], ("different start", field, r["name"]))
        require(history[r["id"]][:1] == history[other["id"]][:1], "first incumbent")
        if branch:
            prefix = max(0, len(_vector(other)) - 1)
            require(
                _vector(r)[:prefix] == _vector(other)[:prefix], "earlier priorities"
            )
            require(
                min(prefix, r.get("proven_goals", 0))
                == min(prefix, other.get("proven_goals", 0)),
                "prefix proof",
            )
            require(
                [e for e in history[r["id"]] if (e[2] or 0) < prefix]
                == [e for e in history[other["id"]] if (e[2] or 0) < prefix],
                "earlier events",
            )
            for row in (r, other):
                require(
                    "vector" not in row
                    or row.get("proven_goals", 0) < prefix
                    or "final_bound" in row,
                    "missing final bound",
                )
        if r["mode"] == "first" or "vector" not in r:
            for field in ("work", "decisions", "conflicts", "status", "upper"):
                require(r[field] == other[field], ("inactive partition", field))


def check_interventions(rows: list[dict], events: list[dict]) -> None:
    """Reject divergent work, starts or earlier priorities before an intervention."""
    base = {r["block"]: r for r in rows if r.get("config") == "last"}
    history = defaultdict(list)
    for e in events:
        history[e["id"]].append((e["cost"], e.get("vector"), e.get("prefix")))
    _check_partition_starts(rows, history)
    starts = {}
    for r in rows:
        if _paired_start(r):
            key = r["name"], r["entry"], r["seed"], r["work_limit"]
            first = history[r["id"]][:1]
            require(
                starts.setdefault(key, first) == first, ("changed first vector", key)
            )
        if r.get("config") not in championship.EXPERIMENTS or not r["work_limit"]:
            continue
        ref = base[r["block"]]
        goal = 2 if r["strategy"] == "guided-full" else 0
        for key in (
            "sha256",
            "strategy",
            "profile",
            "seed",
            "work_limit",
            "first_work",
        ):
            require(r[key] == ref[key], ("unmatched start", key, r["id"]))
        require(history[r["id"]][:1] == history[ref["id"]][:1], "initial vector")
        require(_vector(r)[:goal] == _vector(ref)[:goal], "earlier priorities")
        require(
            min(goal, r.get("proven_goals", 0))
            == min(goal, ref.get("proven_goals", 0)),
            "changed prefix",
        )
        require(
            [e for e in history[r["id"]] if (e[2] or 0) < goal]
            == [e for e in history[ref["id"]] if (e[2] or 0) < goal],
            "earlier incumbent history",
        )
        halve = r["config"] == "halve"
        require(
            _prefix(r, goal, halve=halve) == _prefix(ref, goal, halve=halve),
            ("premature intervention", r["id"]),
        )
        if not any(
            a["goal"] == goal and (not halve or a["result"] == "Unknown")
            for a in ref.get("rounds", [])
        ):
            require(history[r["id"]] == history[ref["id"]], "inactive history")
            for key in ("work", "decisions", "conflicts", "status", "score", "vector"):
                require(r.get(key) == ref.get(key), ("inactive policy", key))


def _adaptation(rows: list[dict]) -> list[str]:
    """Pair each arm with the same guided start and separate priority units."""
    if any(r["config"] in championship.EXPERIMENTS for r in rows):
        return _productivity(rows)
    if not any(r["config"] in ("keep", "repeat", "keep-repeat") for r in rows):
        return []
    ref = {(r["block"], r["config"]): r for r in rows}
    families = defaultdict(list)
    goals = defaultdict(list)
    mismatches = 0
    for r in rows:
        base = ref[r["block"], "portfolio"]
        keys = (
            "sha256",
            "strategy",
            "profile",
            "seed",
            "work_limit",
            "cap_ms",
            "initial_vector",
            "first_work",
        )
        require(all(r.get(k) == base.get(k) for k in keys), "unmatched LNS start")
        if r["work_limit"] and _before_feedback(r) != _before_feedback(base):
            mismatches += 1
        families[r["family"], r["config"]].append(r)
        for a in r.get("rounds", []):
            goals[r["family"], r["config"], a["goal"]].append(a)
    lines = [
        "## Neighborhood feedback",
        "",
        "Pairs compare final vectors then proof against the guided portfolio.",
        f"Work-limited pairs with differing traces before feedback: {mismatches}.",
        "",
        "|Family|Policy|W/T/L vs portfolio|W/T/L vs keep-repeat|",
        "|---|---|---|---|",
    ]
    for (family, policy), runs in families.items():
        lines.append(
            f"|{family}|{policy}|{_paired(runs, ref, 'portfolio')}|"
            f"{_paired(runs, ref, 'keep-repeat')}|"
        )
    lines.extend(
        [
            "",
            "Goals are zero-based. Gain counts only improvements within LNS.",
            "",
            "|Family|Policy|Goal|Tries|Improved|Unknown|Work|Unknown work|Gain/work|",
            "|---|---|---|---|---|---|---|---|---|",
        ]
    )
    for key, attempts in sorted(goals.items()):
        work = sum(a["work"] for a in attempts)
        unknown = [a for a in attempts if a["result"] == "Unknown"]
        cells = [
            *key,
            len(attempts),
            sum(a["result"] == "Sat" for a in attempts),
            len(unknown),
            work,
            sum(a["work"] for a in unknown),
            sum(a["gain"] for a in attempts) / work if work else None,
        ]
        lines.append("|" + "|".join(map(_cell, cells)) + "|")
    return [*lines, ""]


def _ed_load_changes(root: Path, rows: list[dict]) -> None:
    """Count people whose total shifts, hours, nights or weekends changed."""
    baselines = {}
    for row in rows:
        if row["split"] not in ("ed-balanced", "ed-exchange") or not row["witness_id"]:
            continue
        name = row["name"]
        if name not in baselines:
            case = json.loads((root / f"{name}.json").read_text())["case"]
            baselines[name] = ed.verify(
                dict(case, optimize=False), case["greedy"], None
            )["loads"]
        witness = json.loads((root / f"{row['witness_id']}.json").read_text())
        loads = witness["report"]["loads"]
        row["load_changes"] = sum(
            a != b for a, b in zip(baselines[name], loads, strict=True)
        )


def render(root: Path, rows: list[dict]) -> str:
    """Keep limits and first-witness experiments separate. Show raw quality."""
    from report import distribution

    annotate(rows, json.loads((root / "events.json").read_text()))
    groups = defaultdict(list)
    ref = {}
    for r in rows:
        cap = f"{r['cap_ms']}ms" if r["cap_ms"] else f"{r['work_limit']}w"
        family = r.get("report_family", r["family"])
        groups[family, cap, r["mode"], r["entry"]].append(r)
        ref[r["block"], r["entry"]] = r
    metrics = (
        "first_reported_ms gain_ms within_1_ms within_0_ms best_ms proof_ms "
        "at_last_ms first_lns_ms process_ms peak_kib"
    ).split()
    for r in rows:
        if r["config"] == "last":
            ref[r["block"], "last"] = r
        if r["entry"] in ("guided/adaptive", "guided-full/adaptive"):
            ref[r["block"], "adaptive"] = r
    entries = {r["entry"] for r in rows}
    reference = "adaptive"
    if "native-direct" in entries:
        reference = "native-direct"
    elif "branch/adaptive" in entries:
        reference = "partition/adaptive"
    elif "partition/adaptive" in entries:
        reference = "bounds/adaptive"
    lines = [
        "# Championship scorecard",
        "",
        "Times in ms as median/p95/worst. Missing events count beyond the cap.",
        "Wins/ties/losses rank checked quality then proof. Targets use the best",
        "return bound for that input across this run, including ordering twins.",
        "Scores maximize the first priority. Vectors minimize all entries.",
        "",
        "|Family|Cap|Mode|Entry|N|Witnesses|Complete|Limits|vs default|vs matched|"
        f"vs native|vs last|vs {reference}|Initial|Final|First|Gain delay|Within 1|"
        "At bound|Best|Proof|"
        "At last vector|First final LNS gain|Process ms|Peak KiB|",
        "|" + "---|" * 25,
    ]
    for key, runs in groups.items():
        cells = [
            *key,
            len(runs),
            sum(r["witness_id"] is not None for r in runs),
            sum(r["cause"] == "complete" for r in runs),
            sum(r["cause"] == "limit" for r in runs),
        ]
        cells.extend(
            _paired(runs, ref, e)
            for e in ("default", "matched", "native", "last", reference)
        )
        cells.extend(
            ", ".join(_cell(r[k]) for r in runs) for k in ("first_score", "score")
        )
        cells.extend(distribution([r.get(m) for r in runs]) for m in metrics)
        lines.append("|" + "|".join(map(str, cells)) + "|")
    lines.extend(["", *_adaptation(rows)])
    fields = (
        "id name seed entry cap_ms work_limit mode status initial_vector initial_gap "
        "score vector upper gap proven_goals final_bound reference_upper "
        "first_checked_ms "
        "build_ms presolve_ns setup_ns root_ns first_work first_reported_ms "
        "first_gain_ms gain_ms within_1_ms within_0_ms best_ms proof_ms solve_ms "
        "process_ms peak_kib conflicts decisions restarts work phase_choices "
        "lns_tries lns_gains repair_ns propagated lp_work lp_ns main_work lns_work "
        "initial_fraction end_fraction streak before_work after_work first_lns_ms "
        "first_lns_work after_ms at_last_ms reused main_reused "
        "main_improvements main_gain"
    ).split()
    if rows[0]["split"] in championship.ED_LOCKS:
        _ed_load_changes(root, rows)
        fields.extend(
            [
                "hour_range",
                "load_changes",
                "retained",
                "greedy_score",
                "start_score",
                "beat_greedy_ms",
            ]
        )
    lines.extend(
        [
            "",
            "## Individual trials",
            "",
            "|" + "|".join(fields) + "|",
            "|" + "---|" * len(fields),
        ]
    )
    lines.extend(
        "|" + "|".join(_cell(row.get(k)) for k in fields) + "|" for row in rows
    )
    return "\n".join(lines) + "\n"


def _productivity(rows: list[dict]) -> list[str]:
    """Keep release sizes and work by generator and priority."""
    from report import distribution

    groups = defaultdict(list)
    for r in rows:
        for a in r.get("rounds", []):
            key = (
                r["family"],
                r["cap_ms"],
                r["work_limit"],
                r["entry"],
                a["goal"],
                a["kind"],
            )
            groups[key].append(a)
    lines = [
        "## Productivity by priority and selector",
        "",
        "|Family|ms|Work cap|Policy|Goal|Selector|Tries|Sat|Local|Global|Unknown|"
        "Work|Improving|Unknown work|Gain|Gain/work|Released|Setup ms|LP work|",
        "|" + "---|" * 19,
    ]
    for key, attempts in sorted(groups.items()):
        wins = [a for a in attempts if a["result"] == "Sat"]
        unknown = [a for a in attempts if a["result"] == "Unknown"]
        local = sum(a["local"] for a in attempts)
        work = sum(a["work"] for a in attempts)
        gain = sum(a["gain"] for a in wins)
        cells = [
            *key,
            len(attempts),
            len(wins),
            local,
            len(attempts) - len(wins) - local - len(unknown),
            len(unknown),
            work,
            sum(a["work"] for a in wins),
            sum(a["work"] for a in unknown),
            gain,
            gain / work if work else None,
            distribution([a["released"] for a in attempts]),
            sum(a["setup_ns"] for a in attempts) / 1e6,
            sum(a["lp_work"] for a in attempts),
        ]
        lines.append("|" + "|".join(map(_cell, cells)) + "|")
    return [*lines, ""]
