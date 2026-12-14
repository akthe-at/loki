package loki

import "core:time"

// Repair_Report describes the optional exact repair. Work and LP wall time
// are included in the whole solve's totals.
Repair_Report :: struct {
	improved:                                     bool,
	tries, cores, released, conflicts, decisions: int,
	work:                                         f64,
	lp_wall, wall:                                time.Duration,
}

@(private)
repair_supported :: proc(m: ^Model, goals: []Goal) -> bool {
	if len(goals) != 1 || len(m.ints) != 1 || len(m.rules) != 0 {
		return false
	}
	g := goals[0]
	if len(g.vars) != 0 || g.weights == nil {
		return false
	}
	for l, i in g.lits {
		if lit_is_neg(l) || g.weights[i] != -1 {
			return false
		}
	}
	return true
}

// Try the certified bound in a separate solver. Only a feasible improvement
// leaves the repair. Failed-assumption cores widen its neighborhood.
@(private)
repair_at_bound :: proc(
	m: ^Model,
	g: Goal,
	gb: Goal_Bound,
	bound: int,
	best: ^Snapshot,
	budget: f64,
	deadline: time.Tick,
	stop: ^bool,
) -> (
	success: bool,
	stats: Repair_Report,
) {
	proxy := Model {
		formula = m.formula,
	}
	shared := len(proxy.formula.linears)
	proxy.formula.linears = make([dynamic]Linear, 0, shared + 1)
	append(&proxy.formula.linears, ..m.formula.linears[:])
	defer {
		a := clause_allocator(&proxy.formula)
		for row in proxy.formula.linears[shared:] {
			delete(row.lits, a)
			delete(row.weights, a)
			delete(row.enforcement, a)
		}
		delete(proxy.formula.linears)
	}
	add_linear(&proxy, g.lits, g.weights, .Le, bound)
	f, presolve := formula_presolve(
		&proxy.formula,
		deadline = deadline,
		stop = stop,
		work_budget = budget,
	)
	defer formula_destroy(&f)
	s := solver_make(&f)
	defer solver_destroy(&s)
	s.lp_root = .Full
	s.lp_phase = true
	s.lp_objective = i32(gb.slack)
	s.linearization_level = 1
	s.stop = stop

	free := make([]bool, len(best.bools))
	defer delete(free)
	for l in g.lits {
		free[lit_var(l)] = true
	}
	schedule := make([dynamic]Literal, 0, len(best.bools))
	defer delete(schedule)
	for bit, v in best.bools {
		l := lit_pos(Var(v))
		l = l if bit else lit_not(l)
		solver_set_phase(&s, l)
		if !free[v] {
			append(&schedule, l)
		}
	}
	held := make([dynamic]Literal, 0, len(schedule))
	defer delete(held)
	setup_work := len(best.bools)
	for {
		clear(&held)
		for l in schedule {
			if !free[lit_var(l)] {
				append(&held, l)
			}
		}
		setup_work += len(schedule)
		left :=
			budget - deterministic_time(&s) - presolve.work - f64(setup_work) * SEARCH_WORK_SECONDS
		if left <= 0 {
			break
		}
		if deadline != {} {
			s.time_limit = time.tick_diff(time.tick_now(), deadline)
			if s.time_limit <= 0 {
				break
			}
		}
		s.max_deterministic_time = min(left, 0.4) if len(held) > 0 else left
		stats.tries += 1
		r := solve_with_assumptions(&s, held[:])
		if r == .Sat {
			snapshot_save(&s, best)
			success = true
			break
		}
		if len(held) == 0 {
			break
		}
		if r == .Unsat {
			if len(s.failed_assumptions) == 0 {
				break
			}
			stats.cores += 1
			for l in s.failed_assumptions {
				free[lit_var(l)] = true
				stats.released += 1
			}
		} else {
			widen := min(64, len(held))
			for l in held[:widen] {
				free[lit_var(l)] = true
			}
			stats.released += widen
		}
	}
	stats.work = deterministic_time(&s) + presolve.work + f64(setup_work) * SEARCH_WORK_SECONDS
	stats.conflicts = s.conflicts
	stats.decisions = s.decisions
	stats.lp_wall = s.lp_time
	return
}
