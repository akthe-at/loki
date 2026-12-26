"""Validate entire paired blocks, including timeouts and independent references."""

from problems import Problem, Reference, require

PROOF = ("optimal", "infeasible")


def validate(p: Problem, r: dict) -> None:
    """Rescore the complete witness and check the sign and meaning of the bound."""
    status = r["status"]
    label = p.name, r.get("arm", "reference"), r.get("ms"), r.get("rep")
    require(status in (*PROOF, "feasible", "unknown"), label)
    require(0 <= r["setup_ns"] and 0 < r["solve_ns"] <= r["elapsed_ns"], label)
    value, bound, values = r["value"], r["bound"], r["values"]
    require(bound is None or type(bound) is int, label)
    if status in ("unknown", "infeasible"):
        require(value is None and values is None, label)
        require(r["first_ns"] is None and r["last_ns"] is None, label)
        require(status == "unknown" or bound is None, label)
        return
    require(type(value) is int and values is not None and bound is not None, label)
    require(p.score(tuple(values)) == value, (*label, "inconsistent objective", value))
    require(bound >= value if p.maximize else bound <= value, (*label, value, bound))
    if status == "optimal":
        require(bound == value, (*label, "open gap", value, bound))
    if r["first_ns"] is not None:
        require(0 <= r["first_ns"] <= r["solve_ns"], label)
    if r["last_ns"] is not None:
        require(
            r["first_ns"] is not None
            and r["first_ns"] <= r["last_ns"] <= r["solve_ns"],
            label,
        )


def reference(p: Problem) -> Reference:
    """Cross-check published optima against enumeration whenever possible."""
    exact = p.exhaustive()
    if exact is not None:
        require(p.expected in (None, exact), (p.name, p.expected, exact))
        return exact
    return p.expected


def _coverage(p: Problem, trials: list, config: dict) -> None:
    budgets = config["budgets"]
    extension = config["extend_ms"]
    if extension and any(
        r["ms"] == max(budgets) and r["status"] not in PROOF for r in trials
    ):
        budgets = [*budgets, extension]
    expected = {
        (ms, rep, arm)
        for ms in budgets
        for rep in range(config["repeats"])
        for arm in config["arms"]
    }
    actual = {(r["ms"], r["rep"], r["arm"]) for r in trials}
    require(
        expected == actual and len(actual) == len(trials), (p.name, "incomplete trials")
    )
    for r in trials:
        if r["value"] is not None and config["trace"]:
            require(r["first_ns"] is not None and r["last_ns"] is not None, p.name)


def check_block(p: Problem, block: dict, config: dict) -> Reference:
    """Reject dropped, duplicated or unpaired trials and contradictory proofs."""
    require(block["name"] == p.name and block["digest"] == p.digest, p.name)
    trials = block["trials"]
    _coverage(p, trials, config)
    ref = block["reference"]
    exact = reference(p)
    if ref is not None:
        # Older runs can include a reference solve for a model whose
        # published optimum was added later. Check both on replay.
        require(config["reference_ms"] > 0, p.name)
        if ref["status"] in PROOF:
            result = ref["value"] if ref["status"] == "optimal" else "infeasible"
            require(exact in (None, result), (p.name, "conflicting references"))
            exact = result
    else:
        require(exact is not None or not config["reference_ms"], p.name)
    records = trials if ref is None else [*trials, ref]
    for r in records:
        validate(p, r)
    scores = [r["value"] for r in records if r["value"] is not None]
    if isinstance(exact, int):
        scores.append(exact)
    if exact == "infeasible" or any(r["status"] == "infeasible" for r in records):
        require(not scores, (p.name, "infeasible proof with a witness"))
    if scores:
        best = (max if p.maximize else min)(scores)
        if exact is not None:
            require(exact == best, (p.name, "better than reference", best, exact))
        for r in records:
            b = r["bound"]
            if b is not None:
                require(
                    b >= best if p.maximize else b <= best,
                    (p.name, r.get("arm"), "bound excludes a feasible score", b, best),
                )
    return exact
