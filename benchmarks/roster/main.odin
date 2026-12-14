package main

import loki "../.."
import "base:intrinsics"
import "core:fmt"
import "core:os"
import "core:strconv"
import "core:time"

Event :: struct {
	ns, cost: int,
}
Recorder :: struct {
	start:          time.Tick,
	events:         [dynamic]Event,
	first, stopped: bool,
}

record :: proc(data: rawptr, costs: []int) {
	r := (^Recorder)(data)
	append(&r.events, Event{int(time.tick_since(r.start)), costs[0]})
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
	begin := time.tick_now()
	m, goal, opt, err := loki.parse_opb_model(os.args[1])
	assert(err == nil)
	defer loki.model_destroy(&m)
	defer delete(goal.lits)
	defer delete(goal.weights)
	r.start = time.tick_now()
	result: loki.Result
	cost: int
	bits: []bool
	if opt {
		result, cost, bits = loki.model_minimize(&m, goal, search = &s)
	} else {
		result, bits = loki.model_solve(&m, search = &s)
	}
	done := time.tick_now()
	defer delete(bits)
	for e in r.events {
		fmt.println("event", e.ns, e.cost)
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
