"""Compare two verified Loki runs in manifest order, retaining repeated seeds."""

import json
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

from report import compare


def read(path: str) -> list[dict]:
    """Load synthetic Loki trials in their original run order."""
    rows = [json.loads(line) for line in Path(path).read_text().splitlines()]
    return [r for r in rows if r["arm"] == "loki" and r["split"] != "local"]


old, new = map(read, sys.argv[1:])
groups = defaultdict(list)
for before, after in zip(old, new, strict=True):
    for key in ("sha256", "mode", "cap_ms", "split", "seed", "name"):
        if before[key] != after[key]:
            msg = f"mismatched {key} in {after['id']}"
            raise ValueError(msg)
    result = compare(after, before)
    if result < 0:
        print("Regression", after["name"], after["id"], before["score"], after["score"])
    metric = "first_checked_ms" if after["mode"] == "first" else "proof_ms"
    ratio = after[metric] / before[metric] if before[metric] and after[metric] else None
    groups[after["split"], after["mode"], after["cap_ms"]].append((result, ratio))

print("Set mode cap_ms W/T/L median new/old time on pairs finishing both")
for key, pairs in groups.items():
    ratios = [t for _, t in pairs if t is not None]
    counts = "/".join(str(sum(r == v for r, _ in pairs)) for v in (1, 0, -1))
    print(*key, counts, round(median(ratios), 3) if ratios else "-", f"n={len(ratios)}")
