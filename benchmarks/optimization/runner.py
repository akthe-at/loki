"""Run and replay paired optimization experiments. See README.md."""

import argparse
import json
import os
import platform
import re
import sys
from collections.abc import Iterator
from dataclasses import asdict
from hashlib import sha256
from pathlib import Path
from time import perf_counter

from checks import PROOF, check_block, reference
from problems import Problem, generated_cases, require
from public import public_cases, source_manifest
from solvers import Loki, Result, cp_sat

ARMS = ("default", "binary-auto", "cp-sat", "cp-native")
PUBLIC = ("development", "holdout", "knapsack")
SUITES = ("smoke", "controls", "regression", *PUBLIC)


def cases(config: dict, *, fetch: bool = False) -> Iterator[Problem]:
    """Reconstruct the inputs in the order used by the experiment."""
    suite = config["suite"]
    problems = (
        public_cases(suite, fetch=fetch) if suite in PUBLIC else generated_cases(suite)
    )
    for p in problems:
        if re.search(config["only"], p.name):
            yield p


def trial(
    arm: str, p: Problem, ms: int, libs: dict[str, Loki], *, trace: bool
) -> Result:
    """Rebuild both the model and search state on every call."""
    if arm.startswith("cp-"):
        return cp_sat(p, ms, native=arm == "cp-native", trace=trace)
    key = "baseline" if arm.startswith("base-") else "library"
    return libs[key].solve(p, ms, auto=arm.endswith("auto"), trace=trace)


def run_block(config: dict, libs: dict[str, Loki], p: Problem, index: int) -> dict:
    """Rotate the starting arm across instances and repetitions."""
    arms = config["arms"]
    trials = []
    budgets = list(config["budgets"])
    for ms in budgets:
        for rep in range(config["repeats"]):
            cut = (index + rep) % len(arms)
            order = arms[cut:] + arms[:cut]
            for arm in order:
                result = trial(arm, p, ms, libs, trace=config["trace"])
                trials.append(dict(arm=arm, ms=ms, rep=rep, **vars(result)))
        if (
            ms == max(config["budgets"])
            and config["extend_ms"]
            and any(r["ms"] == ms and r["status"] not in PROOF for r in trials)
        ):
            budgets.append(config["extend_ms"])
    ref = None
    if config["reference_ms"] and reference(p) is None:
        ref = asdict(cp_sat(p, config["reference_ms"], native=True))
    return {
        "name": p.name,
        "digest": p.digest,
        "variables": len(p.costs),
        "integers": len(p.integers),
        "rows": len(p.rows),
        "maximize": p.maximize,
        "offset": p.offset,
        "scale": p.scale,
        "reference": ref,
        "trials": trials,
    }


def run(args: argparse.Namespace) -> None:
    """Record provenance and retain every raw answer before validation."""
    import ortools

    root = args.directory
    config = vars(args).copy()
    for key in ("directory", "fetch", "library", "baseline"):
        del config[key]
    config.update(
        python=sys.version,
        platform=platform.platform(),
        ortools=ortools.__version__,
        seed=1,
        workers=1,
        revision=os.getenv("BENCH_REVISION", "unknown"),
        compiler=os.getenv("BENCH_COMPILER", "unknown"),
        sources=sha256(source_manifest(config["suite"]).read_bytes()).hexdigest(),
    )
    libs = {}
    for key, file in (("library", args.library), ("baseline", args.baseline)):
        if file:
            libs[key] = Loki(file)
            config[key] = {
                "file": str(file),
                "sha256": sha256(file.read_bytes()).hexdigest(),
            }
    root.mkdir(exist_ok=True, parents=True)
    with (root / "manifest.json").open("x") as out:
        json.dump(config, out, indent=2)
    start = perf_counter()
    with (root / "trials.jsonl").open("x") as out:
        for index, p in enumerate(cases(config, fetch=args.fetch)):
            block = run_block(config, libs, p, index)
            print(json.dumps(block, separators=(",", ":")), file=out, flush=True)
            check_block(p, block, config)
            print(
                f"{index + 1:4d} {p.name} checked ({perf_counter() - start:.1f}s)",
                flush=True,
            )


def replay(root: Path) -> None:
    """Check inputs and raw answers from scratch, without loading either solver."""
    from report import summarize

    config = json.loads((root / "manifest.json").read_text())
    require(
        config["sources"]
        == sha256(source_manifest(config["suite"]).read_bytes()).hexdigest(),
        "changed input manifest",
    )
    groups = {}
    with (root / "trials.jsonl").open() as raw:
        for p, line in zip(cases(config), raw, strict=True):
            block = json.loads(line)
            exact = check_block(p, block, config)
            require(p.name not in groups, p.name)
            for r in block["trials"]:
                del r["values"]
            groups[p.name] = (p.maximize, exact, block["trials"])
    require(bool(groups), "empty selection")
    summarize(root, config, groups)


def parse() -> argparse.Namespace:
    """Use 12 and 100 ms by default for continuity with the release experiment."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=(*SUITES, "replay"))
    parser.add_argument("directory", type=Path)
    parser.add_argument("--library", type=Path, default=Path("build/optimization.so"))
    parser.add_argument(
        "--baseline", type=Path, help="second build of the private adapter"
    )
    parser.add_argument(
        "--arms",
        nargs="+",
        choices=(*ARMS, "base-default", "base-auto"),
        default=list(ARMS),
    )
    parser.add_argument("--budgets", type=int, nargs="+", default=[12, 100])
    parser.add_argument(
        "--extend-ms",
        type=int,
        default=0,
        help="extra deadline if any arm remains unresolved",
    )
    parser.add_argument(
        "--reference-ms", type=int, default=0, help="separate CP-SAT verification run"
    )
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument(
        "--only", default="", help="regular expression over family/name"
    )
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument(
        "--trace",
        action="store_true",
        help="time first and last solutions with callbacks",
    )
    args = parser.parse_args()
    require(
        args.repeats > 0 and min(args.budgets) > 0 and args.reference_ms >= 0,
        "invalid limit",
    )
    require(
        not args.extend_ms or args.extend_ms > max(args.budgets), "invalid extension"
    )
    require(args.budgets == sorted(set(args.budgets)), "budgets must be increasing")
    require(len(set(args.arms)) == len(args.arms), "duplicate solver")
    require(
        args.baseline is not None or not any(a.startswith("base-") for a in args.arms),
        "missing --baseline",
    )
    return args


if __name__ == "__main__":
    options = parse()
    if options.suite != "replay":
        run(options)
    replay(options.directory)
