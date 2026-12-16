"""Run one CP-SAT trial using the same output protocol as Loki."""

import sys
from pathlib import Path
from time import perf_counter_ns as now

import opb
from ortools.sat.python import cp_model


class Record(cp_model.CpSolverSolutionCallback):
    """Capture incumbent events during search."""

    def on_solution_callback(self) -> None:
        """Record discovery time and cost before optionally stopping."""
        events.append((now() - start, round(self.objective_value)))
        if mode == "first":
            self.stop_search()


path, limit, seed, mode, _, *options = sys.argv[1:]
solver = cp_model.CpSolver()
solver.parameters.num_search_workers = 1
solver.parameters.random_seed = int(seed)
solver.parameters.max_time_in_seconds = int(limit) / 1000
events = []
callback = Record()
begin = now()
n, rows, goal = opb.read(path)
model = cp_model.CpModel()
variables = [model.new_bool_var(str(i)) for i in range(n)]


def expression(terms: opb.Expression) -> cp_model.LinearExpr | int:
    """Translate signed OPB terms into a CP-SAT expression."""
    return sum(
        w * (~variables[i - 1] if neg else variables[i - 1]) for w, i, neg in terms
    )


if options[:1] in (["native-direct"], ["matched-direct"]):
    solver.parameters.cp_model_presolve = False
    solver.parameters.linearization_level = 0
    options[0] = options[0].removesuffix("-direct")
native = options[:1] == ["native"]
for terms, rhs in rows:
    if native and rhs == -1 and all(w == -1 and not neg for w, _, neg in terms):
        model.add_at_most_one(variables[i - 1] for _, i, _ in terms)
    elif native and rhs == 1 and all(w == 1 and not neg for w, _, neg in terms):
        model.add_bool_or(variables[i - 1] for _, i, _ in terms)
    else:
        model.add(expression(terms) >= rhs)
if options and options[0] in ("native", "matched"):
    options = options[1:]
    if options and options[0].endswith(".hints"):
        for x in Path(options[0]).read_text().split():
            model.add_hint(variables[int(x) - 1], 1)
    elif options:
        import lex_cp

        lex_cp.solve(
            model, variables, expression(goal), solver, options[0], mode, begin
        )
        sys.exit()
if options and options[0] in ("spread", "targets"):
    import lex_cp

    lex_cp.solve(model, variables, expression(goal), solver, options[0], mode, begin)
    sys.exit()
if len(options) == 2:
    for x, bit in zip(variables, options[1], strict=True):
        model.add_hint(x, int(bit))
if goal is not None:
    model.minimize(expression(goal))
start = now()
status = solver.solve(model, callback if goal is not None else None)
done = now()
print("branches", solver.num_branches)
print(
    "counts",
    solver.response_proto.num_restarts,
    solver.response_proto.num_binary_propagations,
    solver.response_proto.num_integer_propagations,
)
for stamp, cost in events:
    print("event", stamp, cost)
label = solver.status_name(status).lower()
if label in ("optimal", "feasible"):
    print("bits", *(i + 1 for i, var in enumerate(variables) if solver.value(var)))
    if goal is None:
        label = "feasible"
print(
    "result",
    label,
    round(solver.objective_value),
    round(solver.best_objective_bound),
    start - begin,
    done - start,
    now() - done,
    events[0][0] if events else 0,
    solver.num_conflicts,
    solver.response_proto.deterministic_time,
    "-",
    "-",
    "-",
    "-",
)
