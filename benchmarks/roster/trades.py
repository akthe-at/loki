"""Small ED preference repairs with the rest of the schedule fixed."""

import subprocess
from pathlib import Path
from random import Random

import durations
import ed
import packed_tree
import projection
import runner
import workload
from checks import require


def available_points(s: workload.Schedule) -> list[list[int]]:
    """Cache only static preferences and eligibility, never ownership or rest."""
    return [
        [score if p in allowed else -1 for p, score in enumerate(row)]
        for row, allowed in zip(s.points, s.eligible, strict=True)
    ]


def _ranked(
    jobs: list[int],
    owner: int,
    team: list[int],
    scores: list[list[int]],
    rng: Random,
    count: int,
    *,
    partial: bool,
) -> list[int]:
    """Choose the top half by gain and sample the remaining jobs uniformly."""
    a, b, c, d = team
    prefix = count // 2
    if not partial:
        # Preserve the baseline's stable sort, tie breaks and every random draw.
        def gain(i: int) -> int:
            row = scores[i]
            return max(row[a], row[b], row[c], row[d]) - row[owner]

        rng.shuffle(jobs)
        jobs.sort(key=gain, reverse=True)
        tail = jobs[prefix:]
        return jobs[:prefix] + rng.sample(tail, len(tail))[: count - prefix]

    # The incumbent is eligible and on the team, so ED gains are always 0..3.
    buckets: list[list[int]] = [[], [], [], []]
    for i in jobs:
        row = scores[i]
        buckets[max(row[a], row[b], row[c], row[d]) - row[owner]].append(i)
    ordered = []
    for bucket in reversed(buckets):
        # Only a tie across the cutoff can change membership of the prefix.
        if len(ordered) < prefix < len(ordered) + len(bucket):
            rng.shuffle(bucket)
        ordered.extend(bucket)
    tail = ordered[prefix:]
    return ordered[:prefix] + rng.sample(tail, min(count - prefix, len(tail)))


class Scarcity:
    """Sample a shift with few higher-scoring, calendar-compatible recipients."""

    def __init__(
        self, s: workload.Schedule, scores: list[list[int]], *, policy: str
    ) -> None:
        """Keep the dynamic choices local to one trajectory."""
        self.s = s
        self.scores = scores
        require(policy in ("open", "scarce", "return"), "invalid scarcity policy")
        self.policy = policy
        self.roster = s.roster.copy()
        self.options: dict[int, list[int]] = {}

    def target(self, rng: Random) -> tuple | None:
        """Rank a random dozen by positive choice count, then incumbent score."""
        s = self.s
        if self.roster != s.roster:
            self.options.clear()
            self.roster = s.roster.copy()
        best = None
        for i in rng.sample(range(len(s.roster)), 12):
            row = self.scores[i]
            score = row[s.roster[i]]
            if score == 3:
                continue
            if i not in self.options:
                w = s.week[i]
                self.options[i] = [
                    q
                    for q, v in enumerate(row)
                    if v > score
                    and s.weeks[q][w] < s.case["weekly"]
                    and s.work[q].isdisjoint(s.conflicts[i])
                ]
            options = self.options[i]
            rank = (0 if self.policy == "open" else len(options), score)
            if options and (best is None or rank < best[0]):
                best = rank, i, options
        if best is None:
            return None
        _, i, options = best
        return i, rng.choice(options), len(options)

    def select(self, rng: Random, count: int) -> tuple:
        """Reserve release slots only. Every assignment remains reversible."""
        s = self.s
        target = self.target(rng)
        if target is None:
            team, jobs = select(
                s, rng, 4, count, targeted=True, scores=self.scores, partial=True
            )
            return team, jobs, None
        i, q, n = target
        p = s.roster[i]
        team = [p, q, *rng.sample(sorted(set(range(len(s.work))) - {p, q}), 2)]
        back = None
        released = set()
        for doctor in team:
            jobs = sorted(s.work[doctor])
            picks = _ranked(jobs, doctor, team, self.scores, rng, count, partial=True)
            if doctor == p and i not in picks:
                picks[-1] = i
            if doctor == q and self.policy == "return":
                # Giving up a matching job preserves all four workload totals.
                back = max(
                    (j for j in jobs if s.attrs[j] == s.attrs[i] and s.fits(p, j, i)),
                    key=lambda j: self.scores[j][p] - self.scores[j][q],
                    default=None,
                )
                if back is not None and back not in picks:
                    picks[-1] = back
            released.update(picks)
        return team, released, [i, q, n, back]


def select(
    s: workload.Schedule,
    rng: Random,
    size: int,
    count: int,
    *,
    targeted: bool,
    scores: list[list[int]] | None = None,
    partial: bool = False,
) -> tuple:
    """Sample physicians and release up to count starts each."""
    people = range(len(s.work))
    if targeted:
        # Start from a low-scoring assignment and include someone who wants it.
        i = min(
            rng.sample(range(len(s.roster)), 12), key=lambda j: s.points[j][s.roster[j]]
        )
        p = s.roster[i]
        q = max(
            rng.sample(sorted(s.eligible[i] - {p}), 10), key=lambda x: s.points[i][x]
        )
        team = [p, q, *rng.sample(sorted(set(people) - {p, q}), size - 2)]
    else:
        team = rng.sample(people, size)
    released = set()
    for p in team:
        jobs = sorted(s.work[p])
        if scores is not None:
            released.update(_ranked(jobs, p, team, scores, rng, count, partial=partial))
            continue
        rng.shuffle(jobs)
        if targeted:
            jobs.sort(
                key=lambda j: (
                    max(s.points[j][q] for q in team if q in s.eligible[j])
                    - s.points[j][p]
                ),
                reverse=True,
            )
            # Leave room for compensating trades.
            prefix = count // 2
            jobs = jobs[:prefix] + rng.sample(jobs[prefix:], len(jobs) - prefix)
        released.update(jobs[:count])
    return team, released


def model(s: workload.Schedule, team: list, released: set) -> tuple:
    """Substitute fixed assignments into the original hard and fairness rows."""
    case = s.case
    fixed = {p: s.work[p] - released for p in team}
    rows = []
    pairs = []
    weights = []
    hints = []
    work = {p: [] for p in team}
    for i in sorted(released):
        a, b, _ = case["slots"][i]
        group = []
        for p in team:
            if p not in s.eligible[i] or not s.conflicts[i].isdisjoint(fixed[p]):
                continue
            x = len(pairs)
            pairs.append((i, p))
            group.append(x)
            weights.append(s.points[i][p])
            work[p].append((a, b, x))
            if s.roster[i] == p:
                hints.append(x)
        rows.append((group, [1] * len(group), 1, 1))
    for p in team:
        rows.extend(_limits(s, p, fixed[p], work[p], pairs))
    require(len(hints) == len(released), "lost incumbent")
    return pairs, weights, hints, rows


def _limits(s: workload.Schedule, p: int, fixed: set, work: list, pairs: list) -> list:
    case = s.case
    rows = []
    rows.extend((ids, [1] * len(ids), 0, 1) for ids in ed.cliques(work, case["rest"]))
    weeks = {}
    for _, _, x in work:
        weeks.setdefault(s.week[pairs[x][0]], []).append(x)
    for week, ids in weeks.items():
        cap = case["weekly"] - sum(s.week[i] == week for i in fixed)
        if cap < len(ids):
            rows.append((ids, [1] * len(ids), 0, cap))
    caps = (case["hours"][1], case["capacity"], case["nights"], case["weekend"])
    for k, (lo, hi) in enumerate(s.bands[p]):
        base = sum(s.attrs[i][k] for i in fixed)
        lo = max(lo, case["hours"][0] if k == 0 else 0) - base
        hi = min(hi, caps[k]) - base
        ids = [x for _, _, x in work if s.attrs[pairs[x][0]][k]]
        coeff = [s.attrs[pairs[x][0]][k] for x in ids]
        if lo > 0 or hi < sum(coeff):
            rows.append((ids, coeff, max(0, lo), hi))
    return rows


def _command(
    root: Path,
    ms: int,
    n: str,
    *,
    direct: bool,
    guided: bool = False,
    work: float = 0,
    tree: bool = False,
) -> list:
    require(not (guided and direct), "guided repairs require LP")
    strategy = "priority-direct" if direct else "priority"
    binary = runner.BINARY
    if tree:
        require(
            not (guided or direct or work),
            "tree requires a wall limit and incumbent hints",
        )
        binary = binary.with_name("roster-tree")
        require(binary.exists(), "build the experimental roster-tree adapter")
        strategy = "binary-tree"
    return [
        str(binary),
        str(root / "repair.opb"),
        str(ms),
        "1",
        "hints",
        n,
        "default",
        "portfolio",
        "-",
        str(work),
        "priority-guided" if guided else strategy,
        "-",
        str(root / "repair.hints"),
    ]


def batch(
    root: Path,
    ms: int,
    *,
    direct: bool,
    guided: bool = False,
    work: float = 0,
    tree: bool = False,
) -> subprocess.Popen:
    """Start a resident adapter. Closing stdin ends the request loop."""
    cmd = _command(
        root, ms, "batch", direct=direct, guided=guided, work=work, tree=tree
    )
    return subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE)  # noqa: S603


def loki(
    problem: tuple,
    root: Path,
    ms: int,
    *,
    direct: bool = False,
    guided: bool = False,
    tree: bool = False,
    telemetry: dict | None = None,
    worker: subprocess.Popen | None = None,
) -> tuple:
    """Use the existing speed-built championship adapter with hint priority."""
    pairs, weights, hints, rows = problem
    lines = []
    for ids, coeff, lo, hi in rows:
        least = sum(c for c in coeff if c < 0)
        most = sum(coeff) - least
        for sign, rhs in [(1, lo), (-1, -hi)]:
            if (sign == 1 and lo <= least) or (sign == -1 and hi >= most):
                continue
            terms = " ".join(
                f"{sign * c} x{x + 1}" for x, c in zip(ids, coeff, strict=True)
            )
            lines.append(f"{terms} >= {rhs} ;")
    path = root / "repair.opb"
    hint = root / "repair.hints"
    goal = " ".join(f"{-w} x{x + 1}" for x, w in enumerate(weights) if w)
    path.write_text(
        f"* #variable= {len(pairs)} #constraint= {len(lines)}\nmin: {goal} ;\n"
        + "\n".join(lines)
        + "\n"
    )
    hint.write_text(" ".join(str(x + 1) for x in hints))
    if worker is None:
        cmd = _command(
            root, ms, str(len(pairs)), direct=direct, guided=guided, tree=tree
        )
        raw = subprocess.check_output(cmd, text=True)  # noqa: S603 - local championship binary
    else:
        worker.stdin.write(len(pairs).to_bytes(4, "little"))
        worker.stdin.flush()
        lines = []
        for line in worker.stdout:
            lines.append(line)
            if line.startswith(b"result "):
                break
        raw = b"".join(lines).decode()
    stats, _, bits, cost, bound = runner.decode(raw)
    if telemetry is not None:
        telemetry.update(stats)
    return stats["status"], [x - 1 for x in bits or []], -cost, -bound


def cp(problem: tuple, ms: int, *, native: bool, direct: bool = False) -> tuple:
    """Use the same assignment IDs, bounds and positive hints in CP-SAT."""
    from ortools.sat.python import cp_model

    pairs, weights, hints, rows = problem
    m = cp_model.CpModel()
    v = [m.new_bool_var("") for _ in pairs]
    for ids, coeff, lo, hi in rows:
        variables = [v[x] for x in ids]
        if native and hi == 1 and all(c == 1 for c in coeff):
            if lo:
                m.add_exactly_one(variables)
            else:
                m.add_at_most_one(variables)
        else:
            m.add_linear_constraint(
                cp_model.LinearExpr.weighted_sum(variables, coeff), lo, hi
            )
    for x in hints:
        m.add_hint(v[x], 1)
    m.maximize(cp_model.LinearExpr.weighted_sum(v, weights))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    if direct:
        solver.parameters.cp_model_presolve = False
        solver.parameters.linearization_level = 0
    solver.parameters.random_seed = 1
    solver.parameters.max_time_in_seconds = ms / 1000
    status = solver.status_name(solver.solve(m)).lower()
    bits = (
        [x for x, var in enumerate(v) if solver.value(var)]
        if status in ("optimal", "feasible")
        else []
    )
    return (
        status,
        bits,
        round(solver.objective_value),
        round(solver.best_objective_bound),
    )


def _loki_repair(
    problem: tuple,
    s: workload.Schedule,
    root: Path,
    ms: int,
    worker: subprocess.Popen | None,
    suggestion: dict | None,
    telemetry: dict | None,
    *,
    direct: bool,
    project: bool,
    tree: bool,
) -> tuple:
    pairs, weights, _, _ = problem
    if suggestion is not None:
        # The rounded LP assignment may be infeasible. It influences only
        # search order, never the incumbent score or the feasible set.
        preferred = [
            x for x, (i, p) in enumerate(pairs) if suggestion.get(i, s.roster[i]) == p
        ]
        require(len(preferred) == len(problem[2]), "invalid repair hint")
        problem = pairs, weights, preferred, problem[3]
    reduced = projection.Projection(problem) if project else None
    # Keep the original model when elimination makes the objective constant.
    if reduced is not None and not any(reduced.problem[1]):
        reduced = None
    status, bits, score, bound = loki(
        reduced.problem if reduced else problem,
        root,
        ms,
        direct=direct,
        worker=worker,
        guided=suggestion is not None,
        tree=tree,
        telemetry=telemetry,
    )
    if reduced and status in ("optimal", "feasible"):
        bits = reduced.restore(bits)
        score += reduced.offset
        bound += reduced.offset
    return status, bits, score, bound


def repair(
    s: workload.Schedule,
    team: list,
    released: set,
    arm: str,
    root: Path,
    ms: int,
    worker: subprocess.Popen | None = None,
    *,
    suggestion: dict | None = None,
    project: bool = False,
    reference: list | None = None,
    telemetry: dict | None = None,
) -> tuple:
    """Solve one neighborhood and return changes, status and local gain bound."""
    problem = model(s, team, released)
    if arm.endswith("-counts"):
        arm = arm.removesuffix("-counts")
        problem[3].extend(durations.bounds(s, team, released, problem[0]))
    pairs, weights, hints, _ = problem
    start = sum(weights[x] for x in hints)
    direct = arm.endswith("-direct")
    arm = arm.removesuffix("-direct")
    if arm == "packed":
        status, bits, score, bound = packed_tree.repair(
            problem, ms, reference, telemetry if telemetry is not None else {}
        )
    elif arm in ("loki", "tree"):
        status, bits, score, bound = _loki_repair(
            problem,
            s,
            root,
            ms,
            worker,
            suggestion,
            telemetry,
            direct=direct,
            project=project or arm == "tree",
            tree=arm == "tree",
        )
    else:
        status, bits, score, bound = cp(
            problem, ms, native=arm == "native", direct=direct
        )
    require(status in ("optimal", "feasible", "unknown"), "lost feasible neighborhood")
    if status == "unknown":
        return [], status, None
    require(
        bound >= max(start, score) and (status != "optimal" or score == bound),
        "invalid bound",
    )
    require(
        len(bits) == len(released) and {pairs[x][0] for x in bits} == released,
        "coverage",
    )
    require(sum(weights[x] for x in bits) == score, "invalid preference")
    changes = [pairs[x] for x in bits if s.roster[pairs[x][0]] != pairs[x][1]]
    return changes, status, bound - start


def _graph(s: workload.Schedule, jobs: list) -> dict:
    graph = {}
    allowed = {}
    for i in jobs:
        p = s.roster[i]
        edges = {}
        old = s.attrs[i]
        for j in jobs:
            if s.roster[j] == p or not s.fits(p, j, i):
                continue
            key = p, old, s.attrs[j]
            if key not in allowed:
                load = tuple(
                    a - b + c
                    for a, b, c in zip(s.loads[p], old, s.attrs[j], strict=True)
                )
                allowed[key] = s.penalty(p, load) == 0
            if allowed[key]:
                edges[j] = s.points[j][p] - s.points[i][p]
        graph[i] = edges

    return graph


def _extend(
    s: workload.Schedule, graph: dict, used: set, depth: int, path: list, gain: int
) -> list:
    last = path[-1]
    if len(path) == depth:
        if path[0] in graph[last] and gain + graph[last][path[0]] > 0:
            return path
        return []
    for j, value in graph[last].items():
        q = s.roster[j]
        if q in used or any(s.roster[i] == q for i in path):
            continue
        if found := _extend(s, graph, used, depth, [*path, j], gain + value):
            return found
    return []


def cycles(s: workload.Schedule, jobs: list, depth: int) -> list:
    """Find disjoint improving rotations. Each person gives and takes one job."""
    graph = _graph(s, jobs)
    used = set()

    changes = []
    for i in jobs:
        if s.roster[i] in used:
            continue
        for j, gain in graph[i].items():
            if gain <= 0 or s.roster[j] in used:
                continue
            if path := _extend(s, graph, used, depth, [i, j], gain):
                for k, x in enumerate(path):
                    used.add(s.roster[x])
                    changes.append((x, s.roster[path[k - 1]]))
                break
    return changes


def _options(s: workload.Schedule, src: int, dst: int) -> list:
    jobs = [i for i in sorted(s.work[src]) if s.fits(dst, i, None)]
    best = {}
    for i in jobs:
        for j in [None, *jobs]:
            if j is not None and (
                j <= i
                or (
                    s.week[j] == s.week[i]
                    and s.weeks[dst][s.week[i]] + 2 > s.case["weekly"]
                )
            ):
                continue
            group = [i] if j is None else [i, j]
            a = s.attrs[i]
            if j is not None:
                a = tuple(x + y for x, y in zip(a, s.attrs[j], strict=True))
            gain = sum(s.points[k][dst] - s.points[k][src] for k in group)
            if a not in best or best[a][0] < gain:
                best[a] = gain, group
    return sorted(((gain, a, group) for a, (gain, group) in best.items()), reverse=True)


def bundle(s: workload.Schedule, p: int, q: int) -> list:
    """Combine individually feasible transfers into a feasible two-person exchange."""
    left = _options(s, p, q)
    right = _options(s, q, p)
    for g, a, first in left:
        for h, b, second in right:
            if g + h <= 0:
                break
            if abs(a[0] - b[0]) > 3:
                continue
            delta = tuple(x - y for x, y in zip(a, b, strict=True))
            if s.penalty(
                p, tuple(x - y for x, y in zip(s.loads[p], delta, strict=True))
            ):
                continue
            if not s.penalty(
                q, tuple(x + y for x, y in zip(s.loads[q], delta, strict=True))
            ):
                return [(i, q) for i in first] + [(i, p) for i in second]
    return []
