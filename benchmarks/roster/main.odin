package main

import loki "../.."
import "base:intrinsics"
import "core:fmt"
import "core:os"
import "core:strconv"
import "core:time"

Event :: struct {
	ns, cost, fairness, preference, prefix: int,
}
Recorder :: struct {
	start:          time.Tick,
	search:         ^loki.Search,
	events:         [dynamic]Event,
	first, stopped: bool,
}

record :: proc(data: rawptr, costs: []int) {
	r := (^Recorder)(data)
	e := Event {
		ns     = int(time.tick_since(r.start)),
		cost   = costs[0],
		prefix = r.search.proven_goals,
	}
	if len(costs) == 3 {e.fairness, e.preference = costs[1], costs[2]}
	append(&r.events, e)
	if r.first {
		intrinsics.atomic_store(&r.stopped, true)
	}
}

// Private line protocol for runner.py. Keep I/O out of the search callback.
main :: proc() {
	limit, ok := strconv.parse_int(os.args[2])
	assert(ok && limit > 0)
	seed, valid := strconv.parse_int(os.args[3])
	assert(valid)
	n, parsed := strconv.parse_int(os.args[5])
	assert(parsed && n > 0)
	r := Recorder {
		first = os.args[4] == "first",
	}
	defer delete(r.events)
	s := loki.Search {
		time_limit  = time.Duration(limit) * time.Millisecond,
		seed        = u64(seed),
		on_solution = record,
		data        = &r,
		stop        = &r.stopped,
	}
	r.search = &s
	variant := "default"
	if len(os.args) > 6 {variant = os.args[6]}
	lex := variant == "spread" || variant == "targets"
	if !lex && variant != "default" {
		loki.search_coverage_profile(&s)
		switch variant {
		case "profile":
		case "no-presolve":
			s.presolve = false
		case "level-one":
			s.linearization_level = 1
		case "capped":
			s.lp_root = .Capped
		case "no-phase":
			s.lp_phase = false
		case "no-lns":
			s.no_lns = true
		case "no-repair":
			s.repair_budget = 0
		case:
			panic("unknown profile")
		}
	}
	begin := time.tick_now()
	m, goal, opt, err := loki.parse_opb_model(os.args[1])
	assert(err == nil)
	defer loki.model_destroy(&m)
	defer delete(goal.lits)
	defer delete(goal.weights)
	if len(os.args) > 7 {
		assert(len(os.args[7]) == n)
		for i in 0 ..< n {loki.add_hint(&m, loki.lit_from_dimacs(i + 1), os.args[7][i] == '1')}
	}
	goals: [3]loki.Goal
	if lex {
		assert(n == 9 && opt)
		high, low := fairness_range(&m, variant == "targets")
		// A prefers the third day off. Break ties only after fairness.
		goals = {goal, {vars = {high, low}, coefs = {1, -1}}, {lits = {loki.lit_from_dimacs(7)}}}
	}
	r.start = time.tick_now()
	result: loki.Result
	cost: int
	bits: []bool
	if lex {
		costs: []int
		result, costs, bits = loki.model_minimize_lex(&m, goals[:], search = &s)
		if result == .Sat {cost = costs[0]}
		delete(costs)
	} else if opt {
		result, cost, bits = loki.model_minimize(&m, goal, search = &s)
	} else {
		result, bits = loki.model_solve(&m, search = &s)
	}
	done := time.tick_now()
	defer delete(bits)
	for e in r.events {
		if lex {
			fmt.println("event", e.ns, e.cost, e.fairness, e.preference, e.prefix)
		} else {
			fmt.println("event", e.ns, e.cost)
		}
	}
	if lex {fmt.println("prefix", s.proven_goals)}
	if opt && len(os.args) > 6 {
		lp := s.lp_stats
		fmt.println(
			"lp",
			lp.root_calls,
			lp.root_prunes,
			lp.phase_choices,
			lp.root_rows,
			lp.root_waiting,
		)
	}
	status := "unknown"
	if result == .Sat {
		status = "optimal" if opt && s.optimal else "feasible"
		fmt.print("bits")
		for b, i in bits[:n] {
			if b {fmt.print(" ", i + 1)}
		}
		fmt.println()
	} else if result == .Unsat {
		status = "infeasible"
	}
	fmt.println(
		"result",
		status,
		cost,
		s.bound,
		int(time.tick_diff(begin, r.start)),
		int(time.tick_diff(r.start, done)),
		int(time.tick_since(done)),
		int(s.first_incumbent_time),
		s.conflicts,
		s.deterministic_time,
		int(s.lp_time),
		s.lns_tries,
		s.lns_improvements,
		s.repair_report.tries,
	)
}
