"""Cross-check proofs and report comparable championship blocks."""

import json
from collections import defaultdict
from pathlib import Path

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
        require(_vector(row)[:k] == best[:k], ("prefix", row["id"]))
    return min((r["upper"] for r in witnesses if r["upper"] is not None), default=None)


def check_claims(rows: list[dict]) -> dict:
    """Reject contradictory proofs before reporting or accepting replay."""
    groups = defaultdict(list)
    for r in rows:
        groups[r["name"].replace("permuted-", "balanced-")].append(r)
    bounds = {}
    for group in groups.values():
        bound = _reference(group)
        bounds.update({r["name"]: bound for r in group})
    if any(r.get("config") == "last" for r in rows):
        _check_priority_scope(rows)
    return bounds


def annotate(rows: list[dict], events: list[dict]) -> None:
    """Apply a retrospective reference across equivalent encodings."""
    bounds = check_claims(rows)
    history = defaultdict(list)
    for e in events:
        history[e["id"]].append(e)
    for r in rows:
        bound = bounds[r["name"]]
        log = history[r["id"]]
        if bound is None or not log:
            continue
        r["reference_upper"] = bound
        r["initial_gap"] = bound - r["first_score"]
        r["initial_vector"] = log[0].get("vector", [-r["first_score"]])
        for tol in (0, 1):
            r[f"within_{tol}_ms"] = next(
                (e["ms"] for e in log if -e["cost"] >= bound - tol), None
            )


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
        del record["setup_ns"]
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


def _adaptation(rows: list[dict]) -> list[str]:
    """Pair each arm with the same guided start and separate priority units."""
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


def render(root: Path, rows: list[dict]) -> str:
    """Keep limits and first-witness experiments separate. Show raw quality."""
    from report import distribution

    annotate(rows, json.loads((root / "events.json").read_text()))
    groups = defaultdict(list)
    ref = {}
    for r in rows:
        cap = f"{r['cap_ms']}ms" if r["cap_ms"] else f"{r['work_limit']}w"
        groups[r["family"], cap, r["mode"], r["entry"]].append(r)
        ref[r["block"], r["entry"]] = r
    metrics = (
        "first_reported_ms gain_ms within_1_ms within_0_ms best_ms proof_ms".split()
    )
    lines = [
        "# Championship scorecard",
        "",
        "Times in ms as median/p95/worst. Missing events count beyond the cap.",
        "Wins/ties/losses rank checked quality then proof. Targets use the best",
        "return bound for that input across this run, including ordering twins.",
        "Scores maximize the first priority. Vectors minimize all entries.",
        "",
        "|Family|Cap|Mode|Entry|N|Witnesses|Complete|Limits|vs default|vs matched|"
        "vs native|Initial|Final|First|Gain delay|Within 1|At bound|Best|Proof|",
        "|" + "---|" * 19,
    ]
    for key, runs in groups.items():
        cells = [
            *key,
            len(runs),
            sum(r["witness_id"] is not None for r in runs),
            sum(r["cause"] == "complete" for r in runs),
            sum(r["cause"] == "limit" for r in runs),
        ]
        cells.extend(_paired(runs, ref, e) for e in ("default", "matched", "native"))
        cells.extend(
            ", ".join(_cell(r[k]) for r in runs) for k in ("first_score", "score")
        )
        cells.extend(distribution([r.get(m) for r in runs]) for m in metrics)
        lines.append("|" + "|".join(map(str, cells)) + "|")
    lines.extend(["", *_adaptation(rows)])
    fields = (
        "id name seed entry cap_ms work_limit mode status initial_vector initial_gap "
        "score vector upper gap proven_goals reference_upper first_checked_ms "
        "build_ms presolve_ns setup_ns root_ns first_work first_reported_ms "
        "gain_ms within_1_ms within_0_ms best_ms proof_ms solve_ms process_ms "
        "peak_kib conflicts decisions restarts work phase_choices "
        "lns_tries lns_gains repair_ns"
    ).split()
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
