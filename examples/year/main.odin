package year

import loki "../.."
import "core:fmt"
import "core:math/rand"
import "core:os"
import "core:strconv"
import "core:strings"
import "core:time"

// A year of shifts. 40 doctors and 365 days: 3 doctors each day, nobody works
// two days in a row or more than 30 days, and each doctor can't work about one
// day in five (made up, the same every run).
//
//	odin run examples/year -o:speed                        native sums
//	odin run examples/year -o:speed -- --counter           counter, for comparison
//	odin run examples/year -o:speed -- --min 25            counter for the minimum, native otherwise
//	odin run examples/year -o:speed -- --min 25 --native --seed 3  native sums throughout
//	odin run examples/year -o:speed -- --min 25 --leave 320  doctor 1 is away 320 days: Unsat, and why
//
// --min is the hard case for native sums: "at least 25 of 365" only acts once
// 340 days are already off, and its explanations list all 340. For paired
// timings use scripts/year-bench.sh, which holds restarts and LP settings fixed.
main :: proc() {
	DOCTORS :: 40
	DAYS :: 365
	PER_DAY :: 3
	MAX_SHIFTS :: 30
	USAGE :: "usage: year [--native | --counter | --min-counter] [--min days] [--leave days] [--seed n] [--benchmark]"

	encoding := ""
	benchmark := false
	seed := 2026
	min_shifts, leave := 0, 0
	for i := 1; i < len(os.args); i += 1 {
		switch os.args[i] {
		case "--native", "--counter", "--min-counter":
			if encoding != "" && encoding != os.args[i] {
				fmt.eprintln(USAGE)
				os.exit(2)
			}
			encoding = os.args[i]
		case "--benchmark":
			benchmark = true
		case "--min", "--leave", "--seed":
			n, ok := 0, false
			if i + 1 < len(os.args) {
				n, ok = strconv.parse_int(os.args[i + 1])
			}
			if !ok || n < 0 || (os.args[i] != "--seed" && n > DAYS) {
				fmt.eprintln(USAGE)
				os.exit(2)
			}
			if os.args[i] == "--seed" {
				seed = n
			} else if os.args[i] == "--min" {
				min_shifts = n
			} else {
				leave = n
			}
			i += 1
		case:
			fmt.eprintln(USAGE)
			os.exit(2)
		}
	}

	counter := encoding == "--counter"
	min_counter := min_shifts > 0 && encoding != "--native"

	build_start := time.tick_now()
	m: loki.Model
	defer loki.model_destroy(&m)

	// works[d][n]: doctor d works day n
	works: [DOCTORS][DAYS]loki.Literal
	for d in 0 ..< DOCTORS {
		for n in 0 ..< DAYS {
			works[d][n] = loki.new_bool_var(&m)
		}
	}

	loki.begin_rule(&m, "days off")
	rand.reset(u64(seed))
	unavailable: [DOCTORS][DAYS]bool
	for d in 0 ..< DOCTORS {
		for n in 0 ..< DAYS {
			if rand.int_max(5) == 0 {
				unavailable[d][n] = true
				loki.add_clause(&m, loki.lit_not(works[d][n]))
			}
		}
	}
	loki.end_rule(&m)

	loki.begin_rule(&m, "doctor 1's leave")
	for n in 0 ..< leave {
		loki.add_clause(&m, loki.lit_not(works[0][n]))
	}
	loki.end_rule(&m)

	loki.begin_rule(&m, "no two days in a row")
	for d in 0 ..< DOCTORS {
		for n in 0 ..< DAYS - 1 {
			loki.add_clause(&m, loki.lit_not(works[d][n]), loki.lit_not(works[d][n + 1]))
		}
	}
	loki.end_rule(&m)

	loki.begin_rule(&m, "3 doctors a day")
	day: [DOCTORS]loki.Literal
	for n in 0 ..< DAYS {
		for d in 0 ..< DOCTORS {
			day[d] = works[d][n]
		}
		if counter {
			loki.add_exactly(&m, day[:], PER_DAY)
		} else {
			loki.add_linear(&m, day[:], nil, .Eq, PER_DAY)
		}
	}
	loki.end_rule(&m)

	loki.begin_rule(&m, "at most 30 days each")
	for d in 0 ..< DOCTORS {
		if counter {
			loki.add_at_most(&m, works[d][:], MAX_SHIFTS)
		} else {
			loki.add_linear(&m, works[d][:], nil, .Le, MAX_SHIFTS)
		}
	}
	loki.end_rule(&m)

	if min_shifts > 0 {
		loki.begin_rule(&m, fmt.tprintf("at least %d days each", min_shifts))
		for d in 0 ..< DOCTORS {
			if min_counter {
				loki.add_at_least(&m, works[d][:], min_shifts)
			} else {
				loki.add_linear(&m, works[d][:], nil, .Ge, min_shifts)
			}
		}
		loki.end_rule(&m)
	}
	built := time.tick_since(build_start)

	arm := "counter" if counter else ("minimum" if min_counter else "native")
	if !benchmark {
		fmt.printf(
			"%s: %d variables, %d clauses, %d sums, built in %.2f s\n",
			arm,
			m.formula.num_vars,
			len(m.formula.clauses),
			len(m.formula.linears),
			time.duration_seconds(built),
		)
	}
	build_kib := peak_kib() if benchmark else 0
	solve_start := time.tick_now()
	s := loki.model_solver_make(&m)
	defer loki.solver_destroy(&s)
	search: loki.Search
	if benchmark {
		s.restart_schedule = .Luby
		s.linearization_level = 0
		search.time_limit = 60 * time.Second
	}
	result, solution := loki.model_solver_solve(&m, &s, nil, search = &search)
	elapsed := time.tick_since(solve_start)
	defer delete(solution)
	if benchmark {
		fmt.println(
			seed,
			arm,
			result,
			int(built),
			build_kib,
			int(elapsed),
			peak_kib(),
			s.conflicts,
			s.decisions,
			s.search_work,
			s.profile_propagated,
			s.profile_reasons,
			s.profile_reason_lits,
			s.profile_max_reason,
			int(s.prop_time),
			int(s.analyze_time),
			int(s.profile_linear_time),
		)
		if result != .Sat {return}
	} else {
		fmt.printf("result: %v in %.2f s\n", result, time.duration_seconds(elapsed))
	}
	if result == .Unsat {
		fmt.println("these rules clash:")
		for label in s.failed_assumptions {
			name, _ := loki.model_rule_name(&m, label)
			fmt.printf("  %s\n", name)
		}
		return
	}

	daily: [DAYS]int
	fewest, most := DAYS, 0
	for d in 0 ..< DOCTORS {
		count := 0
		for n in 0 ..< DAYS {
			if loki.lit_is_true(works[d][n], solution) {
				if unavailable[d][n] ||
				   (d == 0 && n < leave) ||
				   (n > 0 && loki.lit_is_true(works[d][n - 1], solution)) {
					fmt.eprintln("invalid shift", d, n)
					os.exit(1)
				}
				daily[n] += 1
				count += 1
			}
		}
		fewest = min(fewest, count)
		most = max(most, count)
	}
	if fewest < min_shifts || most > MAX_SHIFTS {os.exit(1)}
	for count in daily {
		if count != PER_DAY {os.exit(1)}
	}
	if benchmark {return}
	fmt.printf("every doctor works %d to %d days\n", fewest, most)
	fmt.print("first week, who works:")
	for n in 0 ..< 7 {
		fmt.printf("\n  day %d:", n + 1)
		for d in 0 ..< DOCTORS {
			if loki.lit_is_true(works[d][n], solution) {
				fmt.printf(" %d", d + 1)
			}
		}
	}
	fmt.println()
}

// Process high-water mark at the build and solve boundaries on Linux.
peak_kib :: proc() -> int {
	data, err := os.read_entire_file("/proc/self/status", context.allocator)
	if err != nil {return -1}
	defer delete(data)
	remaining := string(data)
	for line in strings.split_lines_iterator(&remaining) {
		if strings.has_prefix(line, "VmHWM:") {
			value := strings.trim_space(strings.trim_suffix(line[6:], "kB"))
			return strconv.parse_int(value) or_else -1
		}
	}
	return -1
}
