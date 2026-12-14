"""CP-SAT reference for the three-day ordered objectives."""

from time import perf_counter_ns as now

from ortools.sat.python import cp_model


def _fairness(
    model: cp_model.CpModel, variables: list, variant: str
) -> cp_model.LinearExpr:
    loads = [sum(variables[p::3]) for p in range(3)]
    high = model.new_int_var(0, 3, "high")
    if variant == "targets":
        misses = [model.new_int_var(0, 3, str(i)) for i in range(3)]
        for miss, count, target in zip(misses, loads, (1, 2, 0), strict=True):
            model.add_abs_equality(miss, count - target)
        model.add_max_equality(high, misses)
        fairness = high
    else:
        low = model.new_int_var(0, 3, "low")
        model.add_min_equality(low, loads)
        model.add_max_equality(high, loads)
        fairness = high - low
    return fairness


def solve(
    model: cp_model.CpModel,
    variables: list,
    coverage: cp_model.LinearExpr,
    solver: cp_model.CpSolver,
    variant: str,
    mode: str,
    begin: int,
) -> None:
    """Share one deadline and pin only proven values between passes."""
    goals = (coverage, _fairness(model, variables, variant), variables[6])
    events = []
    prefix = conflicts = work = 0
    limit = solver.parameters.max_time_in_seconds
    best = bits = None
    bound = 0

    class Record(cp_model.CpSolverSolutionCallback):
        """Track the best complete vector across passes."""

        def on_solution_callback(self) -> None:
            nonlocal best, bits
            stamp = now() - start
            vector = tuple(self.value(g) for g in goals)
            if best is None or vector < best:
                best = vector
                bits = [i for i, x in enumerate(variables, 1) if self.value(x)]
                events.append((stamp, *vector, prefix))
            if mode == "first":
                self.stop_search()

    callback = Record()
    start = now()
    for goal in goals[:1] if mode == "first" else goals:
        model.minimize(goal)
        remaining = limit - (now() - start) / 1e9
        if remaining <= 0:
            break
        solver.parameters.max_time_in_seconds = remaining
        status = solver.solve(model, callback)
        conflicts += solver.num_conflicts
        work += solver.response_proto.deterministic_time
        if not prefix:
            bound = round(solver.best_objective_bound)
        if status != cp_model.OPTIMAL:
            break
        model.add(goal == solver.value(goal))
        prefix += 1
    done = now()
    for e in events:
        print("event", *e)
    print("prefix", prefix)
    label = "unknown"
    if bits is not None:
        print("bits", *bits)
        label = "optimal" if prefix == len(goals) else "feasible"
    print(
        "result",
        label,
        best[0] if best else 0,
        bound,
        start - begin,
        done - start,
        now() - done,
        events[0][0] if events else 0,
        conflicts,
        work,
        "-",
        "-",
        "-",
        "-",
    )
