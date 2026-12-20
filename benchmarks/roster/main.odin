package main

import loki "../.."
import "base:intrinsics"
import "core:fmt"
import "core:os"
import "core:strconv"
import "core:strings"
import "core:time"

Event :: struct {
	ns, cost, fairness, preference, prefix: int,
}
Recorder :: struct {
	trace:          [dynamic]Choice,
	start:          time.Tick,
	search:         ^loki.Search,
	events:         [dynamic]Event,
	rounds:         [dynamic]loki.Lns_Round,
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

record_round :: proc(data: rawptr, round: loki.Lns_Round) {
	append(&(^Recorder)(data).rounds, round)
}

read_groups :: proc(path: string, n: int) -> [dynamic][]loki.Var {
	data, err := os.read_entire_file(path, context.allocator)
	assert(err == nil)
	defer delete(data)
	rest := string(data)
	groups: [dynamic][]loki.Var
	for line in strings.split_lines_iterator(&rest) {
		if len(line) == 0 {continue}
		words := strings.split(line, " ")
		defer delete(words)
		group := make([]loki.Var, len(words))
		for word, i in words {
			id, ok := strconv.parse_int(word)
			assert(ok && 0 <= id && id < n)
			group[i] = loki.Var(id)
		}
		append(&groups, group)
	}
	assert(len(groups) > 0)
	return groups
}

// Private line protocol for runner.py. Keep I/O out of the search callback.
main :: proc() {
	if os.args[5] == "batch" {
		// The caller replaces the OPB and hints between requests. Only the
		// process is reused. Every request creates a fresh model and search.
		for {
			buf: [4]byte
			for offset := 0; offset < len(buf); {
				count, err := os.read(os.stdin, buf[offset:])
				if count == 0 {
					assert(offset == 0)
					return
				}
				assert(err == nil)
				offset += count
			}
			n := int(buf[0]) | int(buf[1]) << 8 | int(buf[2]) << 16 | int(buf[3]) << 24
			assert(n > 0)
			run_trial(n)
			free_all(context.temp_allocator)
		}
	}
	n, parsed := strconv.parse_int(os.args[5])
	assert(parsed && n > 0)
	run_trial(n)
}

run_trial :: proc(n: int) {
	limit, ok := strconv.parse_int(os.args[2])
	assert(ok && limit > 0)
	seed, valid := strconv.parse_int(os.args[3])
	assert(valid)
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
	defer delete(r.rounds)
	groups: [dynamic][]loki.Var
	defer {
		for group in groups {delete(group)}
		delete(groups)
	}
	champ := len(os.args) == 13
	defer delete(r.trace)
	if champ {
		if os.args[12] == "trace" {
			s.on_initial_decision = trace
		} else if os.args[12] != "-" {
			data, read_err := os.read_entire_file(os.args[12], context.allocator)
			assert(read_err == nil)
			defer delete(data)
			words := strings.fields(string(data))
			defer delete(words)
			for word in words {
				id, valid_id := strconv.parse_int(word)
				assert(valid_id && 1 <= id && id <= n)
				loki.add_hint(&m, loki.lit_from_dimacs(id), true)
			}
		}
		switch os.args[10] {
		case "default":
		case "binary-tree", "binary-auto":
			assert(#config(LOKI_EXPERIMENTAL_PB, false), "build the experimental adapter")
		case "priority-guided":
			s.prioritize_hints = true
			s.lp_root = .Full_Guided
			s.linearization_level = 2
		case "priority", "priority-direct":
			s.prioritize_hints = true
			if os.args[10] == "priority-direct" {s.linearization_level = 0}
		case "polarity":
			s.initial_search = .Polarity
		case "activity":
			s.initial_search = .Activity
		case "coefficients":
			s.initial_search = .Coefficients
		case "relaxation":
			s.initial_search = .Relaxation
		case "bounds":
			loki.search_adaptive_profile(&s, 1 if os.args[11] == "-" else 3)
			s.lp_bounds = .Adaptive
		case "branch":
			loki.search_branch_profile(&s, 1 if os.args[11] == "-" else 3)
		case "partition":
			loki.search_partition_profile(&s, 1 if os.args[11] == "-" else 3)
		case "guided", "guided-presolve", "guided-full":
			s.initial_search = .Selective if os.args[11] == "-" else .Relaxation
			if os.args[10] != "guided" {s.presolve = true}
			if os.args[10] == "guided-full" {s.lp_root = .Full}
		case "selective":
			s.initial_search = .Selective
		case "strong":
			s.initial_search = .Selective; s.lp_root = .Full
		case "lp-clauses", "lp-clauses-full":
			s.initial_search = .Selective
			s.lp_bounds = .Clauses
			if os.args[10] == "lp-clauses-full" {s.lp_root = .Full}
		case "ranked-clauses", "ranked-two":
			s.initial_search = .Relaxation
			s.presolve = true
			s.lp_root = .Full
			if os.args[10] == "ranked-clauses" {s.lp_bounds = .Clauses}
			if os.args[10] == "ranked-two" {s.linearization_level = 2}
		case "clause-rows":
			s.initial_search = .Selective
			// Keep SAT clauses and expose their nonbinary disjunctions to level 1.
			for clause in m.formula.clauses {
				if len(clause) > 2 {loki.add_linear(&m, clause, nil, .Ge, 1)}
			}
		case "level-two", "level-two-full":
			s.initial_search = .Selective
			s.linearization_level = 2
			if os.args[10] == "level-two-full" {s.lp_root = .Full}
		case "reduced":
			s.initial_search = .Selective; s.presolve = true
		case "objective":
			s.initial_search = .Objective
		case "lp":
			s.lp_phase = true
		case "full":
			s.lp_root = .Full
		case "full-lp":
			s.lp_root = .Full_Guided
		case "presolve":
			s.presolve = true
		case "no-lp":
			s.linearization_level = 0
		case:
			panic("unknown strategy")
		}
	}
	if len(os.args) >= 10 {
		s.on_lns_round = record_round
		policy := os.args[7]
		if champ && policy == "adaptive" {
			policy = "short" if os.args[11] == "-" else "reset-short-free-alternatives-advice"
		}
		switch policy {
		case "portfolio":
		case "keep", "repeat", "keep-repeat", "last":
			s.lns_final_only = os.args[7] == "last"
			s.lns_keep_size = os.args[7] != "repeat"
			s.lns_repeat = os.args[7] != "keep"
		case "reset",
		     "halve",
		     "short",
		     "free",
		     "reset-free",
		     "reset-short",
		     "reset-short-free",
		     "advice",
		     "alternatives",
		     "reset-advice",
		     "reset-short-advice",
		     "reset-short-free-advice",
		     "reset-short-free-alternatives",
		     "narrow",
		     "narrow-short-free-alternatives",
		     "narrow-short-free-advice",
		     "narrow-short-free-alternatives-advice",
		     "reset-short-free-alternatives-advice":
			s.lns_final_only, s.lns_keep_size, s.lns_repeat = true, true, true
			s.lns_tuning = {
				relaxation     = strings.contains(policy, "advice"),
				alternatives   = strings.contains(policy, "alternatives"),
				start_fraction = 0.1 if strings.contains(policy, "narrow") else 0.5 if strings.contains(policy, "reset") else 0,
				halve          = policy == "halve",
				short          = strings.contains(policy, "short"),
				free_integers  = strings.contains(policy, "free"),
			}
		case "off":
			s.no_lns = true
		case "random":
			s.lns_only = .Random_Variables
		case "graph":
			s.lns_only = .Constraint_Graph
		case "constraints":
			s.lns_only = .Random_Constraints
		case "groups":
			groups = read_groups(os.args[8], n)
			s.lns_only = .Groups
			s.lns_groups = groups[:]
		case:
			panic("unknown selector")
		}
		work, valid_work := strconv.parse_f64(os.args[9])
		assert(valid_work && work >= 0)
		if work > 0 {
			s.max_deterministic_time = work
			s.time_limit = 0
		}
	} else if len(os.args) > 7 {
		assert(len(os.args[7]) == n)
		for i in 0 ..< n {loki.add_hint(&m, loki.lit_from_dimacs(i + 1), os.args[7][i] == '1')}
	}
	goals: [3]loki.Goal
	if champ && os.args[11] != "-" {
		lex = true
		goals = ranked(&m, goal, os.args[11], strings.contains(os.args[11], "/spread-"))
	} else if lex {
		assert(n == 9 && opt)
		high, low := fairness_range(&m, variant == "targets")
		// A prefers the third day off. Break ties only after fairness.
		goals = {goal, {vars = {high, low}, coefs = {1, -1}}, {lits = {loki.lit_from_dimacs(7)}}}
	}
	defer if champ && lex {
		delete(goals[1].vars)
		delete(goals[1].coefs)
		delete(goals[2].weights)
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
		when #config(LOKI_EXPERIMENTAL_PB, false) {
			if champ && (os.args[10] == "binary-tree" || os.args[10] == "binary-auto") {
				result, cost, bits = loki.experimental_pb(
					&m,
					goal,
					&s,
					adaptive = os.args[10] == "binary-auto",
				)
			} else {result, cost, bits = loki.model_minimize(&m, goal, search = &s)}
		} else {result, cost, bits = loki.model_minimize(&m, goal, search = &s)}
	} else if champ {
		// model_solve exports only conflicts and work. Read the remaining
		// counters before destroying the same one-shot solver.
		solver := loki.model_solver_make(&m)
		defer loki.solver_destroy(&solver)
		result, bits = loki.model_solver_solve(&m, &solver, nil, search = &s)
		s.decisions, s.restarts, s.propagated =
			solver.decisions, solver.restarts, solver.propagated
	} else {
		result, bits = loki.model_solve(&m, search = &s)
	}
	done := time.tick_now()
	defer delete(bits)
	if champ {
		lp := s.lp_stats
		fmt.println(
			"meter",
			s.restarts,
			s.propagated,
			int(s.presolve_report.wall),
			s.presolve_report.work,
			s.presolve_report.fixed,
			int(lp.setup_time),
			lp.setup_work,
			int(lp.root_time),
			lp.root_work,
		)
		for c in r.trace {
			id := int(loki.lit_var(c.literal)) + 1
			fmt.println("choice", -id if loki.lit_is_neg(c.literal) else id, c.saved, c.lp)
		}
	}
	if len(os.args) >= 10 {
		fmt.println(
			"stats",
			s.decisions,
			int(s.lns_build_time),
			int(s.repair_report.wall),
			s.repair_report.work,
			s.first_incumbent_work,
		)
		fmt.println("account", s.lp_work, s.lns_reused, s.lns_main_reused)
		for a in r.rounds {
			fmt.println(
				"round",
				a.kind,
				a.result,
				a.local,
				a.released,
				a.work,
				int(a.setup),
				a.goal,
				a.fraction,
				a.gain,
			)
			fmt.println(
				"effort",
				a.pool,
				a.selected,
				a.holds,
				a.start_work,
				a.setup_work,
				a.lp_work,
				a.next_fraction,
				int(a.start_time),
				int(a.end_time),
				int(a.lp_time),
				a.conflicts,
				a.decisions,
				a.propagated,
			)
			when loki.LOKI_LNS_PROFILE {
				fmt.println(
					"domains",
					a.fixed,
					a.objective,
					a.integers,
					a.positive,
					a.open,
					a.overlap,
					a.components,
					a.constraints,
					a.propagation,
					a.reused,
					a.trace,
				)
			}
		}
	}
	for e in r.events {
		if lex {
			fmt.println("event", e.ns, e.cost, e.fairness, e.preference, e.prefix)
		} else {
			fmt.println("event", e.ns, e.cost)
		}
	}
	if lex {fmt.println("prefix", s.proven_goals)}
	if b, ok := s.final_bound.?; ok {fmt.println("final_bound", b)}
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
