package main

import loki "../.."
import "base:intrinsics"
import "core:c/libc"
import "core:fmt"
@(require) import "core:mem"
import "core:os"
import "core:strconv"
import "core:strings"
import "core:time"

USAGE :: `usage: loki [options] <file.cnf | file.opb>

  --format F           how to print the answer:
                         stats        the answer, a self-check and solver stats (default)
                         competition  the SAT / pseudo-Boolean competition format (s and v lines)
                         gophersat    exactly what gophersat 1.4 prints, to swap loki in for it
  --max-conflicts N    stop after N conflicts
  --max-work S         stop after S seconds of deterministic time: counted work,
                       about a second each on a typical machine, the same on every run
  --time-limit S       stop after S seconds (like 2 or 0.5)
  --opt-profile P      OPB profile: default, coverage, binary-tree or binary-auto
  --seed N             OPB optimization seed for neighbourhood search (default 0)

A .opb file is read as OPB, anything else as DIMACS CNF. An OPB file with a
min: line is optimized: each better solution prints "o <cost>", and the
answer is OPTIMUM FOUND once no better one exists. A solve that hits a limit,
or gets Ctrl-C or SIGTERM, stops cleanly and reports Unknown, or for an
objective the best solution so far (SATISFIABLE).

Solver settings come from the environment: LOKI_RESTARTS=luby|geometric,
LOKI_MINIMIZE=none|local|recursive, LOKI_PHASE_SAVING=0.
`

Format :: enum {
	Stats,
	Competition,
	Gophersat,
}

// stop_requested is set by the signal handler and read by the solver.
stop_requested: bool

on_signal :: proc "c" (sig: libc.int) {
	intrinsics.atomic_store(&stop_requested, true)
}

main :: proc() {
	// In debug builds (-debug), report any memory that was never freed.
	when ODIN_DEBUG {
		track: mem.Tracking_Allocator
		mem.tracking_allocator_init(&track, context.allocator)
		context.allocator = mem.tracking_allocator(&track)
		defer {
			if len(track.allocation_map) > 0 {
				fmt.eprintf("=== %v allocations not freed: ===\n", len(track.allocation_map))
				for _, entry in track.allocation_map {
					fmt.eprintf("- %v bytes @ %v\n", entry.size, entry.location)
				}
			}
			mem.tracking_allocator_destroy(&track)
		}
	}

	path := ""
	format := Format.Stats
	search: loki.Search
	profile := "default"
	requires_objective := false
	for i := 1; i < len(os.args); i += 1 {
		arg := os.args[i]
		switch arg {
		case "--format":
			ok := i + 1 < len(os.args)
			if ok {
				switch os.args[i + 1] {
				case "stats":
					format = .Stats
				case "competition":
					format = .Competition
				case "gophersat":
					format = .Gophersat
				case:
					ok = false
				}
			}
			if !ok {
				fmt.eprintf("loki: --format needs stats, competition or gophersat\n\n%s", USAGE)
				os.exit(2)
			}
			i += 1
		case "--max-conflicts", "--max-work", "--time-limit":
			ok := i + 1 < len(os.args)
			if ok && arg == "--max-conflicts" {
				search.max_conflicts, ok = strconv.parse_int(os.args[i + 1], 10)
				ok &&= search.max_conflicts > 0
			} else if ok && arg == "--max-work" {
				search.max_deterministic_time, ok = strconv.parse_f64(os.args[i + 1])
				ok &&= search.max_deterministic_time > 0 && search.max_deterministic_time < 1e9
			} else if ok {
				seconds: f64
				seconds, ok = strconv.parse_f64(os.args[i + 1])
				ok &&= seconds > 0 && seconds < 1e9
				search.time_limit = time.Duration(seconds * f64(time.Second))
			}
			if !ok {
				fmt.eprintf("loki: %s needs a number above 0\n\n%s", arg, USAGE)
				os.exit(2)
			}
			i += 1
		case "--opt-profile":
			if i + 1 >= len(os.args) {
				fmt.eprintf("loki: missing optimization profile\n\n%s", USAGE)
				os.exit(2)
			}
			profile = os.args[i + 1]
			switch profile {
			case "default", "coverage", "binary-tree", "binary-auto":
			case:
				fmt.eprintf("loki: unknown optimization profile %s\n\n%s", profile, USAGE)
				os.exit(2)
			}
			requires_objective = true
			i += 1
		case "--seed":
			ok := i + 1 < len(os.args)
			if ok {
				search.seed, ok = strconv.parse_u64(os.args[i + 1], 10)
			}
			if !ok {
				fmt.eprintf("loki: --seed needs an unsigned 64-bit integer\n\n%s", USAGE)
				os.exit(2)
			}
			requires_objective = true
			i += 1
		case "-h", "--help":
			fmt.print(USAGE)
			return
		case:
			if strings.has_prefix(arg, "-") || path != "" {
				fmt.eprint(USAGE)
				os.exit(2)
			}
			path = arg
		}
	}
	if path == "" {
		fmt.eprint(USAGE)
		os.exit(2)
	}

	opb := strings.has_suffix(path, ".opb")
	if requires_objective && !opb {
		fmt.eprintln("loki: --opt-profile and --seed require an OPB objective")
		os.exit(2)
	}
	if format == .Gophersat {
		fmt.printf("c solving %s\n", path)
	}
	f: loki.Formula
	err: loki.Parse_Error
	if opb {
		m: loki.Model
		objective: loki.Goal
		has_objective: bool
		m, objective, has_objective, err = loki.parse_opb_model(path)
		defer delete(objective.lits)
		defer delete(objective.weights)
		if err == nil && has_objective {
			defer loki.model_destroy(&m)
			libc.signal(libc.SIGINT, on_signal)
			libc.signal(libc.SIGTERM, on_signal)
			switch profile {
			case "binary-tree":
				search.binary_search = .Tree
			case "binary-auto":
				search.binary_search = .Auto
			case "coverage":
				loki.search_coverage_profile(&search)
			}
			optimize(&m, objective, &search, format)
			return
		}
		f = m.formula
		delete(m.rules)
	} else {
		f, err = loki.parse_dimacs(path)
	}
	if err != nil {
		if format == .Gophersat {
			fmt.eprintf("could not parse problem: %v\n", err)
		} else {
			fmt.eprintln("parse error:", err)
		}
		os.exit(1)
	}
	defer loki.formula_destroy(&f)
	if requires_objective {
		fmt.eprintln("loki: --opt-profile and --seed require an OPB objective")
		os.exit(2)
	}

	s := loki.solver_make(&f)
	defer loki.solver_destroy(&s)
	s.max_conflicts = search.max_conflicts
	s.max_deterministic_time = search.max_deterministic_time
	s.time_limit = search.time_limit
	s.stop = &stop_requested
	apply_env_settings(&s)
	libc.signal(libc.SIGINT, on_signal)
	libc.signal(libc.SIGTERM, on_signal)

	switch format {
	case .Stats:
		print_stats_run(&s, f)
	case .Competition, .Gophersat:
		print_answer(loki.solve(&s), s.values[:], opb, format)
	}
}

// optimize minimizes an OPB file's objective and prints the answer. The
// solver settings from the environment don't apply here.
optimize :: proc(m: ^loki.Model, objective: loki.Goal, search: ^loki.Search, format: Format) {
	print_cost :: proc(data: rawptr, costs: []int) {
		fmt.printf("o %d\n", costs[0])
	}
	search.stop = &stop_requested
	search.on_solution = print_cost
	n := int(m.formula.num_vars) // the file's variables; the solve adds its own
	start := time.now()
	result, cost, solution := loki.model_minimize(m, objective, context.allocator, search)
	defer delete(solution)
	elapsed := time.since(start)

	if format == .Stats {
		fmt.println("result:   ", result)
		if result == .Sat {
			fmt.println("cost:     ", cost)
			fmt.println("optimal:  ", search.optimal)
			fmt.println("bound:    ", search.bound)
			check := loki.formula_satisfied(m.formula, solution)
			fmt.println("check:    ", "ok" if check else "FAILED")
		}
		fmt.println("solutions:", search.solutions)
		fmt.println("conflicts:", search.conflicts)
		fmt.printf(
			"time:      %.2f ms (deterministic: %.2f)\n",
			time.duration_milliseconds(elapsed),
			search.deterministic_time,
		)
		return
	}

	b := strings.builder_make()
	defer strings.builder_destroy(&b)
	switch result {
	case .Unsat:
		strings.write_string(&b, "s UNSATISFIABLE\n")
	case .Unknown:
		strings.write_string(&b, "s UNKNOWN\n")
	case .Sat:
		strings.write_string(&b, "s OPTIMUM FOUND\nv " if search.optimal else "s SATISFIABLE\nv ")
		for i in 0 ..< n {
			if !solution[i] {
				strings.write_byte(&b, '-')
			}
			strings.write_byte(&b, 'x')
			strings.write_int(&b, i + 1)
			strings.write_byte(&b, ' ')
		}
		strings.write_byte(&b, '\n')
	}
	fmt.print(strings.to_string(b))
}

// apply_env_settings reads the solver settings from the environment (CLI only;
// the library takes struct fields).
apply_env_settings :: proc(s: ^loki.Solver) {
	// LOKI_PHASE_SAVING=0 turns phase saving off.
	if value, found := os.lookup_env("LOKI_PHASE_SAVING", context.temp_allocator);
	   found && value == "0" {
		s.phase_saving = false
	}

	// LOKI_MINIMIZE=none|local|recursive
	if value, found := os.lookup_env("LOKI_MINIMIZE", context.temp_allocator); found {
		switch value {
		case "none":
			s.minimize = .None
		case "local":
			s.minimize = .Local
		case "recursive":
			s.minimize = .Recursive
		}
	}

	// LOKI_RESTARTS=luby|geometric
	if value, found := os.lookup_env("LOKI_RESTARTS", context.temp_allocator); found {
		switch value {
		case "luby":
			s.restart_schedule = .Luby
		case "geometric":
			s.restart_schedule = .Geometric
		}
	}
}

// print_answer prints the answer in the SAT competition format for CNF, and
// the pseudo-Boolean one for OPB: an s line, then on Sat a v line with every
// variable. gophersat follows them too, except that for an OPB file it treats
// a decision problem as optimizing cost 0: "o 0" and "s OPTIMUM FOUND" instead
// of "s SATISFIABLE".
print_answer :: proc(result: loki.Result, values: []loki.LBool, opb: bool, format: Format) {
	b := strings.builder_make()
	defer strings.builder_destroy(&b)
	switch result {
	case .Unsat:
		strings.write_string(&b, "s UNSATISFIABLE\n")
	case .Unknown:
		strings.write_string(&b, "s UNKNOWN\n")
	case .Sat:
		if opb {
			if format == .Gophersat {
				strings.write_string(&b, "o 0\ns OPTIMUM FOUND\nv ")
			} else {
				strings.write_string(&b, "s SATISFIABLE\nv ")
			}
			for v, i in values {
				if v != .True {
					strings.write_byte(&b, '-')
				}
				strings.write_byte(&b, 'x')
				strings.write_int(&b, i + 1)
				strings.write_byte(&b, ' ')
			}
			strings.write_byte(&b, '\n')
		} else {
			strings.write_string(&b, "s SATISFIABLE\nv ")
			for v, i in values {
				strings.write_int(&b, i + 1 if v == .True else -(i + 1))
				strings.write_byte(&b, ' ')
			}
			strings.write_string(&b, "0\n")
		}
	}
	fmt.print(strings.to_string(b))
}

// print_stats_run solves and prints the settings, the answer, a self-check and
// the solver's statistics.
print_stats_run :: proc(s: ^loki.Solver, f: loki.Formula) {
	fmt.println("phase saving:", "on" if s.phase_saving else "off")
	fmt.println("minimize:", s.minimize)
	fmt.println("restart schedule:", s.restart_schedule)

	start := time.now()
	result := loki.solve(s)
	elapsed := time.since(start)

	fmt.println("result:   ", result)

	// Self-check: a Sat answer must satisfy every ORIGINAL clause and sum.
	if result == .Sat {
		assignment := make([]bool, f.num_vars)
		defer delete(assignment)
		for &b, i in assignment {
			b = s.values[i] == .True
		}
		fmt.println("check:    ", "ok" if loki.formula_satisfied(f, assignment) else "FAILED")
	}

	// learnts holds the learned clauses still alive; reduce_db removed the rest.
	learned := len(s.learnts) + s.clauses_deleted
	fmt.printf(
		"time:      %.2f ms (deterministic: %.2f)\n",
		time.duration_milliseconds(elapsed),
		loki.deterministic_time(s),
	)
	// Profile builds only: where the solve time went.
	when loki.LOKI_PROFILE {
		total := time.duration_milliseconds(elapsed)
		Row :: struct {
			name: string,
			d:    time.Duration,
		}
		rows := [?]Row {
			{"propagate", s.prop_time},
			{"pick_unassigned", s.pick_time},
			{"analyze", s.analyze_time},
		}
		for row in rows {
			ms := time.duration_milliseconds(row.d)
			fmt.printf("  %-16s %8.1f ms  %5.1f%%\n", row.name, ms, 100 * ms / total)
		}
	}
	fmt.println("conflicts:", s.conflicts)
	fmt.println("decisions:", s.decisions)
	fmt.println("restarts: ", s.restarts)
	fmt.println("learned:  ", learned)
	fmt.println("deleted:", s.clauses_deleted)
	fmt.println("alive:", learned - s.clauses_deleted)
	fmt.println("reductions:", s.reductions)
	// Learned-clause literals left after minimization, and the share removed
	// (MiniSat's "conflict literals ... % deleted").
	pct_deleted :=
		100 * f64(s.max_literals - s.tot_literals) / f64(s.max_literals) if s.max_literals > 0 else 0
	fmt.printf("conflict literals: %d (%.2f%% deleted)\n", s.tot_literals, pct_deleted)

	// Clause quality: average LBD and glue count (LBD <= 2) over live learned clauses.
	avg_lbd, glue := loki.learned_lbd_stats(s)
	fmt.printf("avg lbd:   %.2f\n", avg_lbd)
	fmt.println("glue:     ", glue)
}
