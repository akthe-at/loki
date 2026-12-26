"""Pinned external inputs. Keep the source files in the ignored bench directory."""

import csv
import gzip
from collections.abc import Iterator
from decimal import Decimal
from hashlib import sha256
from io import BytesIO, TextIOWrapper
from itertools import groupby
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

from problems import Clause, Problem, Row, clause, require

ROOT = Path("bench/optimization/inputs")
SOURCES = Path(__file__).with_name("sources.txt")
BASES = {
    "williams": "https://zenodo.org/records/21976185/files/",
    "orlib": "https://people.brunel.ac.uk/~mastjjb/jeb/orlib/files/",
    "maxsat": "https://www.cs.toronto.edu/maxsat-lib/maxsat-instances/downloads/weighted/",
    "kplib": "https://raw.githubusercontent.com/likr/kplib/c5bea0df8169749caaba5ce7dfcf21437aa1ca5c/",
    "xiang": "https://raw.githubusercontent.com/dnlfm/knapsack-01-instances/bfab27c480c51116dbf01366036ba2fd648e2660/xiang_instances_01_KP/",
}
# OR-Library gapinfo.html gives the optima for maximization, in file order.
GAP = {
    "gap1": (336, 327, 339, 341, 326),
    "gap2": (434, 436, 420, 419, 428),
    "gap3": (580, 564, 573, 570, 564),
    "gap4": (656, 644, 673, 647, 664),
    "gap5": (563, 558, 564, 568, 559),
    "gap6": (761, 759, 758, 752, 747),
}
# Optimal set cover costs from Computers & Operations Research 166,
# article 106620, Table 7. See README.md for the source.
COVER = {
    "scp41": 429,
    "scp42": 512,
    "scp43": 516,
    "scp44": 494,
    "scp45": 512,
    "scp46": 560,
}


def source_manifest(suite: str) -> Path:
    """Separate archives keep the development and holdout manifests replayable."""
    return SOURCES.with_name("knapsack.txt") if suite == "knapsack" else SOURCES


def files(split: str, *, fetch: bool) -> Iterator[tuple[str, bytes]]:
    """Verify cached bytes on every run, including replays. Never extract archives."""
    for line in source_manifest(split).read_text().splitlines():
        part, digest, key = line.split()
        if part not in (split, "both"):
            continue
        path = ROOT / key
        if not path.exists() and fetch:
            source, name = key.split("/", 1)
            with urlopen(BASES[source] + name, timeout=60) as response:  # noqa: S310 - pinned HTTPS sources
                raw = response.read()
            require(sha256(raw).hexdigest() == digest, (key, "unexpected download"))
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
        require(path.exists(), f"Missing {path}. Run again with --fetch")
        data = path.read_bytes()
        require(sha256(data).hexdigest() == digest, (key, "checksum mismatch"))
        yield key, data


def scaled(tokens: list[str]) -> tuple[int, tuple[int, ...]]:
    """Convert decimal source values to exact integers in a common unit."""
    scale = 10 ** max(len(t.partition(".")[2]) for t in tokens)
    return scale, tuple(int(Decimal(t) * scale) for t in tokens)


def sack(key: str, data: bytes) -> Problem:
    """Read profit/weight pairs from KPLIB and the Xiang instances."""
    source, family, *rest = key.split("/")
    count, *tokens = data.decode().split()
    n = int(count)
    require(len(tokens) == 1 + 2 * n, key)
    scale, (capacity, *pairs) = scaled(tokens)
    name = f"{source}-{family}/{'-'.join(rest)}" if rest else f"{source}/{family}"
    row = Row(tuple(range(n)), tuple(pairs[1::2]), 0, capacity)
    return Problem(name, tuple(pairs[::2]), (row,), scale=scale)


def williams(size: str, data: bytes) -> Iterator[Problem]:
    """Select five replicates per family. Never read the solution vectors."""
    selected = {}
    items: dict[str, list[tuple[int, int]]] = {}
    with ZipFile(BytesIO(data)) as archive:
        with archive.open(f"instances_{size}.csv") as raw:
            for meta in csv.DictReader(TextIOWrapper(raw, encoding="utf-8")):
                key = meta["instance_id"]
                if 1 <= int(meta["replicate"]) <= 5:
                    require(
                        key not in selected and int(meta["n"]) == int(size[1:]), key
                    )
                    require(meta["optimal_status"] == "proven_optimal", key)
                    selected[key] = meta
                    items[key] = []
        with archive.open(f"items_{size}.csv") as raw:
            for item in csv.DictReader(TextIOWrapper(raw, encoding="utf-8")):
                key = item["instance_id"]
                if key in items:
                    require(int(item["item_index"]) == 1 + len(items[key]), key)
                    items[key].append((int(item["weight"]), int(item["profit"])))
    for key, meta in selected.items():
        n = int(meta["n"])
        require(n > 0 and len(items[key]) == n, key)
        weights, profits = zip(*items[key], strict=True)
        require(min(weights) > 0 and min(profits) > 0, key)
        yield Problem(
            f"williams-{meta['family']}/{key}",
            profits,
            (Row(tuple(range(n)), weights, 0, int(meta["capacity"])),),
            expected=int(meta["optimal_objective_value"]),
        )


def orlib(name: str, data: bytes) -> Iterator[Problem]:
    """Read every item or job in an OR-Library instance without reducing it."""
    tokens = iter(data.decode().split())

    def take(n: int) -> tuple[int, ...]:
        return tuple(int(next(tokens)) for _ in range(n))

    if name.startswith("scp"):
        m, n = take(2)
        costs = take(n)
        cover = []
        for _ in range(m):
            k = int(next(tokens))
            cover.append(Row(tuple(i - 1 for i in take(k)), (1,) * k, 1, k))
        yield Problem(
            f"cover/{name}",
            costs,
            tuple(cover),
            maximize=False,
            expected=COVER.get(name),
        )
    elif name.startswith("gap"):
        require(int(next(tokens)) == len(GAP[name]), name)
        for index, optimum in enumerate(GAP[name], 1):
            m, n = take(2)
            profits = take(n * m)
            weights = [take(n) for _ in range(m)]
            cap = take(m)
            jobs = tuple(
                Row(tuple(range(i, m * n, n)), (1,) * m, 1, 1) for i in range(n)
            )
            bins = tuple(
                Row(tuple(range(i * n, (i + 1) * n)), weights[i], 0, cap[i])
                for i in range(m)
            )
            yield Problem(
                f"assignment/{name}-{index}", profits, jobs + bins, expected=optimum
            )
    else:
        require(name in ("mknap1", "mknapcb1"), name)
        for index in range(1, int(next(tokens)) + 1):
            n, m = take(2)
            scale, (optimum, *costs) = scaled([next(tokens) for _ in range(n + 1)])
            weights = [take(n) for _ in range(m)]
            rows = tuple(
                Row(tuple(range(n)), w, 0, cap)
                for w, cap in zip(weights, take(m), strict=True)
            )
            # Sample each capacity ratio in the larger series.
            if name == "mknap1" or index in (1, 11, 21):
                yield Problem(
                    f"multi/{name}-{index}",
                    tuple(costs),
                    rows,
                    expected=optimum or None,
                    scale=scale,
                )
    require(next(tokens, None) is None, name)


def wcnf(name: str, data: bytes) -> Problem:
    """Require the penalty variable to be true exactly when its soft clause fails."""
    lines = (
        s for s in data.decode().splitlines() if s.strip() and not s.startswith("c")
    )
    kind, fmt, n, count, top = next(lines).split()
    require((kind, fmt) == ("p", "wcnf"), name)
    costs = [0] * int(n)
    rows = []
    offset = 0
    original: list[Clause] = []
    for line in lines:
        w, *body, end = map(int, line.split())
        require(
            w > 0
            and end == 0
            and body
            and all(1 <= abs(lit) <= int(n) for lit in body),
            (name, line),
        )
        hard = w >= int(top)
        original.append((None if hard else w, tuple(body)))
        if hard:
            rows.append(clause(tuple(body)))
        elif len(body) == 1:
            lit = body[0]
            costs[abs(lit) - 1] += -w if lit > 0 else w
            if lit > 0:
                offset += w
        else:
            costs.append(w)
            penalty = len(costs)
            rows.append(clause((*body, penalty)))
            rows.extend(clause((-lit, -penalty)) for lit in body)
    require(len(original) == int(count), name)
    return Problem(
        name,
        tuple(costs),
        tuple(rows),
        maximize=False,
        offset=offset,
        clauses=tuple(original),
    )


def members(archive: ZipFile, split: str) -> Iterator[tuple[str, str]]:
    """Select by source family and name only, before any solver is run."""
    sizes = (
        {"auc_paths": 2, "spinGlass": 5, "random": 4}
        if split == "development"
        else {"auc_scheduling": 1, "auc_regions": 1, "dimacs_mod": 5, "qcp": 1}
    )

    def group(path: str) -> tuple[str, str]:
        _, family, name = path.rsplit("/", 2)
        if family.startswith("auc_"):
            return family, name.split("_")[3]
        if family == "qcp":
            return family, name.split("_")[3]
        return family, ""

    paths = (p for p in archive.namelist() if p.endswith(".wcnf.gz"))
    for (family, _), names in groupby(
        sorted(paths, key=lambda p: (group(p), p)), group
    ):
        for path in list(names)[: sizes.get(family, 0)]:
            yield family, path


def public_cases(split: str, *, fetch: bool = False) -> Iterator[Problem]:
    """Stream one source file at a time, leaving the holdout out of development."""
    require(split in ("development", "holdout", "knapsack"), split)
    for key, data in files(split, fetch=fetch):
        if key.startswith("williams/"):
            yield from williams(Path(key).stem.removeprefix("knapsack_"), data)
        elif key.startswith("orlib/"):
            yield from orlib(Path(key).stem, data)
        elif key.startswith("maxsat/"):
            with ZipFile(BytesIO(data)) as archive:
                for family, path in members(archive, split):
                    name = Path(path).name.removesuffix(".wcnf.gz")
                    yield wcnf(f"{family}/{name}", gzip.decompress(archive.read(path)))
        else:
            yield sack(key, data)
