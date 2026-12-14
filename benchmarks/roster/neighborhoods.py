"""Synthetic balanced assignments and overlapping sets of complete choices."""

import json
from pathlib import Path
from random import Random

import cases
from checks import require

SPLITS = {"tune": (101, 103), "holdout": (211, 223)}
KINDS = ("days", "worker", "scarce")


def balanced(seed: int, *, review: bool = False) -> dict:
    """Require every position and equal loads. Maximize preferred matches."""
    rng = Random(seed)  # noqa: S311 - synthetic data
    data = cases.generate("balanced", seed, 14, 8, 2)
    staff = data["staff"]
    if review:
        data["kind"] = "review"
        data["slots"] = {
            f"case{i}": {
                "role": f"category{i % 4}",
                "need": 1,
                "start": 0,
                "end": 0,
            }
            for i in range(56)
        }
        data["rest"] = 0
        data["eligible"] = {f"category{i}": rng.sample(staff, 6) for i in range(4)}
    else:
        data["eligible"]["N"] = staff[:5]
        data["locks"] = {"0.0.D": "H"}
    slots = list(data["slots"])
    data.update(
        full=True,
        unavailable={p: rng.sample(slots[1:], 6) for p in staff},
        capacity=dict.fromkeys(staff, 7),
        preferred={s: rng.sample(staff, 4) for s in slots},
        objectives=["maximize preferred matches"],
    )
    return data


def groups(data: dict, kind: str) -> str:
    """Emit one group per line, with zero-based original Boolean IDs."""
    slots, staff = data["slots"], data["staff"]
    order = list(range(len(slots) * len(staff)))
    rng = Random(data["seed"])  # noqa: S311 - fixed permutations
    if kind == "bits":
        rng.shuffle(order)
    if kind == "positions":
        blocks = [order[i : i + len(staff)] for i in range(0, len(order), len(staff))]
        rng.shuffle(blocks)
        order = [v for block in blocks for v in block]
    buckets = {}
    for i, (s, slot) in enumerate(slots.items()):
        role = slot["role"]
        day = slot["start"] // 24
        if kind in ("days", "bits", "positions"):
            keys = [day - 1, day]
        elif kind == "worker":
            keys = [
                (p, day // 7)
                for p in data["eligible"][role]
                if s not in data["unavailable"].get(p, [])
            ]
        elif kind == "scarce":
            keys = [(role, day // 7)] if role == "N" else []
        else:
            require(kind == "category", kind)
            keys = [role]
        for key in keys:
            buckets.setdefault(key, []).extend(
                order[i * len(staff) : (i + 1) * len(staff)]
            )
    return "".join(" ".join(map(str, ids)) + "\n" for ids in buckets.values())


def freeze(root: Path) -> dict:
    """Freeze tuning and holdout OPBs before selecting configurations."""
    hashes = {}
    for split, seeds in SPLITS.items():
        for seed in seeds:
            for review in (False, True):
                data = balanced(seed, review=review)
                name = f"{split}-{data['kind']}-{seed}"
                cases.make_input(root, name, data)
                hashes[name] = cases.digest(root / f"{name}.opb")
    require(len(set(hashes.values())) == len(hashes), "repeated input")
    return hashes


def _inputs(root: Path, suite: str) -> dict:
    if suite in ("lns-coverage", "lns-no-repair", "lns-root"):
        hashes = {}
        for name in ("easy480", "short480"):
            cases.make_input(root, name, cases.coverage_case(name))
            hashes[name] = cases.digest(root / f"{name}.opb")
        return hashes
    prefix = (
        "holdout-balanced" if suite == "lns-matched" else suite.removeprefix("lns-")
    )
    return {k: v for k, v in freeze(root).items() if k.startswith(prefix)}


def plan(root: Path, suite: str) -> list[dict]:
    """Alternate configurations within each instance and seed block."""
    jobs = []
    for name, digest in _inputs(root, suite).items():
        data = json.loads((root / f"{name}.json").read_text())["case"]
        kinds = ("category", "worker") if data["kind"] == "review" else KINDS
        if suite == "lns-matched":
            kinds = ("days", "positions", "bits")
        profile = "profile" if name.endswith("480") else "default"
        if suite == "lns-no-repair":
            profile = "no-repair"
        for kind in kinds:
            (root / f"{name}.{kind}").write_text(groups(data, kind))
        for block, (seed, cap, work) in enumerate(budgets(suite)):
            configs = ["off", "random", "graph", "constraints", "portfolio", *kinds]
            if suite == "lns-matched":
                configs = ["portfolio", "constraints", *kinds]
            if not work:
                configs.append("cpsat")
            if block % 2:
                configs.reverse()
            for config in configs:
                group = config if config in kinds else ""
                jobs.append(
                    {
                        "id": f"{len(jobs):04}",
                        "name": name,
                        "split": suite,
                        "seed": seed,
                        "block": block,
                        "cap_ms": cap,
                        "work_limit": work,
                        "mode": "solve",
                        "arm": "cpsat" if config == "cpsat" else "loki",
                        "config": config,
                        "group": group,
                        "sha256": digest,
                        "profile": profile,
                        "group_hash": cases.digest(root / f"{name}.{group}")
                        if group
                        else "",
                    }
                )
    return jobs


def budgets(suite: str) -> list[tuple]:
    """Use the same deterministic work cap within each Loki block."""
    if suite == "lns-matched":
        return [(s, 1000, 0) for s in (1, 2, 3, 4, 5, 1, 2)] + [
            (s, 0, 1.0) for s in range(1, 6)
        ]
    if suite == "lns-no-repair":
        return [(s, 1000, 0) for s in (1, 2, 1)]
    if suite == "lns-root":
        return [(s, 0, 3.2) for s in (1, 2)]
    if suite == "lns-tune":
        return [(seed, 0, 1.0) for seed in (1, 2)]
    return [(seed, 1000, 0) for seed in (1, 2, 1)] + [
        (1, 10000, 0),
        (1, 60000, 0),
        (1, 0, 1.0),
        (2, 0, 1.0),
    ]
