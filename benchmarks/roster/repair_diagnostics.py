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
        if projected:
            self.arms.append("projected")
        if tree:
            self.arms.extend(("tree", "tree-counts", "matched-counts", "native-counts"))

    def fallback(self, directory: Path, data: dict) -> Iterator[tuple]:
        """Freeze the original Loki trajectory before each on-time fallback solve."""
        seed = data["seed"]
        events = json.loads((directory / f"{seed}-loki-priced.json").read_text())
        case, start, bands = self.s.case, self.s.roster, self.s.bands
        result = verify(case, start, "loki-priced", events, data["seconds"])
        row = dict(data, arm="loki-priced", **result)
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
            "loki" if guided else arm,
            self.scratch,
            ms,
            self.workers.get(trial),
            suggestion=hint if guided else None,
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
        return dict(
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
) -> Iterator[dict]:
    """Use private scratch files, leaving each input directory untouched."""
    for path in sorted(directory.glob("[0-9]*.json")):
        if not path.stem.isdecimal():
            continue
        data = json.loads(path.read_text())
        require(data["size"] == 4 and 1 <= data["count"] <= 8, "unsupported release")
        with TemporaryDirectory() as tmp, ExitStack() as stack:
            comparison = Comparison(
                data, Path(tmp), stack, projected=projected, tree=tree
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
        help="use actual fallback releases from saved loki-priced events",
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
    args = parser.parse_args()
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
        ):
            if writer is None:
                writer = csv.DictWriter(
                    sys.stdout, fieldnames=list(record), lineterminator="\n"
                )
                writer.writeheader()
            writer.writerow(record)
    if writer is None:
        parser.error("no saved fair starts")
