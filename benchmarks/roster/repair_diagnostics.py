"""Compare local ED proofs on identical priced releases from saved fair starts."""

import argparse
import csv
import json
import sys
from collections.abc import Iterator
from contextlib import ExitStack
from itertools import islice
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter
from typing import NamedTuple

import ed
import screening
import trades
import workload
from checks import require
from trade_bench import verify
from trade_report import _frozen_sampler, releases


class Trial(NamedTuple):
    """A backend and exactly one active limit."""

    arm: str
    ms: int
    work: float = 0


def classify(status: str, gain: int | None, optimum: int | None) -> str:
    """Separate proof failures from losses against a known optimum."""
    if status == "optimal":
        return "proved"
    if optimum is None:
        return "unresolved"
    # The verified incumbent is always available, including on timeout.
    best = max(0, gain or 0)
    if best == optimum:
        return "proof_only"
    return "partial" if best else "missed"


def reconcile(rows: list[dict], upper: int) -> int | None:
    """Require a matching witness and bound before using an optimum as truth."""
    lower = max([0, *(r["gain"] for r in rows if r["gain"] is not None)])
    bound = min([upper, *(r["bound"] for r in rows if r["bound"] is not None)])
    require(lower <= bound, "contradictory repair bounds")
    return lower if lower == bound else None


class Comparison:
    """Keep the incumbent fixed and the adapter processes warm across releases."""

    def __init__(
        self,
        data: dict,
        scratch: Path,
        stack: ExitStack,
        *,
        projected: bool = False,
        tree: bool = False,
        stability: bool = False,
    ) -> None:
        """Rebuild the common start and verify the original roster."""
        case = ed.generate(data["seed"])
        start = data["stages"][-1]["roster"]
        self.s = workload.Schedule(case, start, workload.targets(case))
        score = workload.measure(case, start, self.s.bands)
        require(
            score["points"] == data["start"] and score["penalty"] == 0, "invalid start"
        )
        self.points = score["points"]
        self.sample, self.index, _, bounds = _frozen_sampler(
            self.s, data, indexed=True, recover=True, priced=True
        )
        self.upper = self.points + bounds[0]
        self.scratch = scratch
        self.stack = stack
        self.workers = {}
        self.arms = ["loki", "guided", "matched", "native"]
        self.stability = stability
        if stability:
            self.arms = [
                "loki",
                "tree-counts",
                "packed-counts",
                "stable",
                "matched",
                "native",
            ]
        if projected:
            self.arms.append("projected")
        if tree:
            self.arms.extend(("tree", "tree-counts", "matched-counts", "native-counts"))

    def fallback(self, directory: Path, data: dict) -> Iterator[tuple]:
        """Freeze the original Loki trajectory before each on-time fallback solve."""
        seed = data["seed"]
        control = "loki-priced-counts" if self.stability else "loki-priced"
        events = json.loads((directory / f"{seed}-{control}.json").read_text())
        case, start, bands = self.s.case, self.s.roster, self.s.bands
        result = verify(case, start, control, events, data["seconds"])
        row = dict(data, arm=control, **result)
        stream = releases(case, start, bands, row, events)
        for j, (s, team, released, event) in enumerate(stream):
            if event["t"] > data["seconds"]:
                break
            if j == 0:
                self.s = s
                self.index = screening.Index(s, trades.available_points(s))
            if event["status"] not in ("screened", "recovered"):
                yield j, team, released
            self.points += max(0, event["gain"])

    def solve(self, trial: Trial, team: list, released: set, hint: dict) -> dict:
        """Measure through result decoding, then verify the complete assignment."""
        arm, ms, work = trial
        guided = arm in ("guided", "projected")
        tree = arm in ("tree", "tree-counts")
        if (arm == "loki" or guided or tree) and trial not in self.workers:
            self.workers[trial] = self.stack.enter_context(
                trades.batch(
                    self.scratch, ms, direct=False, guided=guided, work=work, tree=tree
                )
            )
        stats = {}
        begin = perf_counter()
        changes, status, bound = trades.repair(
            self.s,
            team,
            released,
            "packed-counts" if arm == "stable" else "loki" if guided else arm,
            self.scratch,
            ms,
            self.workers.get(trial),
            suggestion=hint if guided else None,
            reference=self.s.roster if arm == "stable" else None,
            telemetry=stats,
            project=arm == "projected",
        )
        elapsed = 1000 * (perf_counter() - begin)
        gain = None
        if status != "unknown":
            roster = self.s.roster.copy()
            for i, p in changes:
                require(i in released and p in team, "wrong release")
                roster[i] = p
            check = workload.measure(self.s.case, roster, self.s.bands)
            require(check["penalty"] == 0, "lost fairness")
            gain = check["points"] - self.points
            require(
                gain <= bound and (status != "optimal" or gain == bound), "score drift"
            )
        if stats.get("tie_status"):
            self._check_tie(team, released, changes, gain, stats)
        details = {}
        if self.stability:
            details = {
                "changes": len(changes),
                "tie_status": stats.get("tie_status"),
                "saved": stats.get("tie_after", 0) - stats.get("tie_before", 0),
                "tie_ms": 1000 * stats.get("tie_s", 0),
            }
        return dict(
            **details,
            arm=arm,
            ms=ms if not work else None,
            work_limit=work or None,
            status=status,
            gain=gain,
            bound=bound,
            elapsed_ms=elapsed,
            **{
                k: stats.get(k)
                for k in (
                    "build_ms",
                    "solve_ms",
                    "first_reported_ms",
                    "work",
                    "lp_ns",
                    "setup_ns",
                    "root_ns",
                    "lp_work",
                    "decisions",
                    "conflicts",
                )
            },
        )

    def _check_tie(
        self, team: list, released: set, changes: list, gain: int, stats: dict
    ) -> None:
        """Independently minimize changes in the unprojected model, outside timing."""
        self._check_points(stats["primary"], gain)
        if stats["tie_status"] != "optimal":
            require(changes == stats["primary"], "lost primary witness")
            return
        pairs, w, hints, rows = trades.model(self.s, team, released)
        target = sum(w[x] for x in hints) + gain
        rows.append((list(range(len(w))), w, target, target))
        loyalty = [int(x in hints) for x in range(len(w))]
        status, bits, score, upper = trades.cp(
            (pairs, loyalty, hints, rows), 1000, native=False
        )
        require(
            status == "optimal"
            and score == upper == len(released) - len(changes) == stats["tie_after"],
            "independent tie proof failed",
        )
        require(
            len(bits) == len(released)
            and {pairs[x][0] for x in bits} == released
            and sum(loyalty[x] for x in bits) == score,
            "invalid tie reference",
        )
        self._check_points([pairs[x] for x in bits], gain)

    def _check_points(self, changes: list, gain: int) -> None:
        roster = self.s.roster.copy()
        for i, p in changes:
            roster[i] = p
        score = workload.measure(self.s.case, roster, self.s.bands)
        require(
            score["penalty"] == 0 and score["points"] == self.points + gain,
            "invalid tie roster",
        )

    def release(
        self, j: int, ms: int, team: list, released: set, *, sweep: bool
    ) -> Iterator[dict]:
        """Rotate backend order and run optional follow-ups on baseline misses."""
        hint = {}
        bound, moves, source = self.index.recover(team, released, suggestion=hint)
        if moves:
            roster = self.s.roster.copy()
            for i, p in moves:
                require(i in released and p in team, "wrong recovered release")
                roster[i] = p
            score = workload.measure(self.s.case, roster, self.s.bands)
            require(
                score["penalty"] == 0 and score["points"] == self.points + bound,
                "invalid recovery",
            )
        upper = min(bound, self.upper - self.points)
        offset = j % len(self.arms)
        order = self.arms[offset:] + self.arms[:offset]
        rows = [self.solve(Trial(arm, ms), team, released, hint) for arm in order]
        baseline = next(row for row in rows if row["arm"] == "loki")
        if sweep and baseline["status"] != "optimal":
            more = [Trial("loki", m) for m in (2, 5, 12, 25, 50, 100) if m != ms]
            more.extend(Trial("loki", ms, w) for w in (0.005, 0.017, 0.05))
            rows.extend(self.solve(t, team, released, hint) for t in more)
        if reconcile(rows, upper) is None and not source:
            # The reference never participates in a timed comparison.
            ref = self.solve(Trial("matched", 1000), team, released, hint)
            ref["arm"] = "reference"
            rows.append(ref)
        witnesses = [*rows, {"gain": bound, "bound": bound}] if source else rows
        optimum = reconcile(witnesses, upper)
        for row in rows:
            yield dict(
                release=j,
                kind="skip" if not bound else "recovery" if source else "fallback",
                screen=bound,
                optimum=optimum,
                reason=classify(row["status"], row["gain"], optimum),
                **row,
            )


def diagnose(
    directory: Path,
    n: int,
    *,
    sweep: bool,
    fallback: bool = False,
    projected: bool = False,
    tree: bool = False,
    stability: bool = False,
) -> Iterator[dict]:
    """Use private scratch files, leaving each input directory untouched."""
    for path in sorted(directory.glob("[0-9]*.json")):
        if not path.stem.isdecimal():
            continue
        data = json.loads(path.read_text())
        require(data["size"] == 4 and 1 <= data["count"] <= 8, "unsupported release")
        with TemporaryDirectory() as tmp, ExitStack() as stack:
            comparison = Comparison(
                data,
                Path(tmp),
                stack,
                projected=projected,
                tree=tree,
                stability=stability,
            )
            stream = (
                comparison.fallback(directory, data)
                if fallback
                else ((j, *comparison.sample()) for j in range(n))
            )
            for j, team, released in islice(stream, n):
                for row in comparison.release(
                    j, data["ms"], team, released, sweep=sweep
                ):
                    require(not fallback or row["kind"] == "fallback", "fallback drift")
                    yield dict(
                        run=directory.name,
                        seed=data["seed"],
                        sample=data.get("sample_seed", 1),
                        **row,
                    )


if __name__ == "__main__":
    from ortools.sat.python import cp_model  # noqa: F401 - warm the CP adapter

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", type=Path, nargs="+")
    parser.add_argument("--frozen", type=int, default=100)
    parser.add_argument(
        "--sweep",
        action="store_true",
        help="profile baseline misses at other time and work limits",
    )
    parser.add_argument(
        "--fallback",
        action="store_true",
        help="use saved fallback releases from the corresponding live control",
    )
    parser.add_argument(
        "--projected",
        action="store_true",
        help="also eliminate fixed and binary choices in guided Loki",
    )
    parser.add_argument(
        "--tree",
        action="store_true",
        help="compare the LP tree and duration bounds across backends",
    )
    parser.add_argument(
        "--stability",
        action="store_true",
        help="compare the packed adapter and check minimum-change proofs with CP-SAT",
    )
    args = parser.parse_args()
    if args.stability and (args.tree or args.projected):
        parser.error("--stability selects a separate set of backends")
    if args.frozen < 1:
        parser.error("expected a positive release count")
    writer = None
    for directory in args.roots:
        for record in diagnose(
            directory,
            args.frozen,
            sweep=args.sweep,
            fallback=args.fallback,
            projected=args.projected,
            tree=args.tree,
            stability=args.stability,
        ):
            if writer is None:
                writer = csv.DictWriter(
                    sys.stdout, fieldnames=list(record), lineterminator="\n"
                )
                writer.writeheader()
            writer.writerow(record)
    if writer is None:
        parser.error("no saved fair starts")
