package year

import loki "../.."
import "core:fmt"
import "core:math/rand"
import "core:os"
import "core:strconv"
import "core:time"

// A year of shifts. 40 doctors and 365 days: 3 doctors each day, nobody works
// two days in a row or more than 30 days, and each doctor can't work about one
// day in five (made up, the same every run).
//
//	odin run examples/year -o:speed                        native sums (Lesson 14)
//	odin run examples/year -o:speed -- --counter           Lesson 12's counter, for comparison
//	odin run examples/year -o:speed -- --min 25            everyone works at least 25 days too (see below)
//	odin run examples/year -o:speed -- --min 25 --leave 320  doctor 1 is away 320 days: Unsat, and why
//
// --min is the hard case for native sums: "at least 25 of 365" only acts once
// 340 days are already off, and its explanations list all 340. Luby restarts
// (the default for problems with sums) keep the search from getting stuck:
// 10 made-up years each solve in under 4 s. Lesson 14 part 3, section 8, has
// the measurements.
main :: proc() {
	DOCTORS :: 40
	DAYS :: 365
	PER_DAY :: 3
	MAX_SHIFTS :: 30
	USAGE :: "usage: year [--counter] [--min days] [--leave days]"

	counter := false
	min_shifts, leave := 0, 0
	for i := 1; i < len(os.args); i += 1 {
		switch os.args[i] {
		case "--counter":
			counter = true
		case "--min", "--leave":
			n, ok := 0, false
			if i + 1 < len(os.args) {
				n, ok = strconv.parse_int(os.args[i + 1])
			}
			if !ok || n < 0 || n > DAYS {
				fmt.eprintln(USAGE)
				os.exit(2)
			}
			if os.args[i] == "--min" {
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
	rand.reset(2026)
	for d in 0 ..< DOCTORS {
		for n in 0 ..< DAYS {
			if rand.int_max(5) == 0 {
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
			if counter {
				loki.add_at_least(&m, works[d][:], min_shifts)
			} else {
				loki.add_linear(&m, works[d][:], nil, .Ge, min_shifts)
			}
		}
		loki.end_rule(&m)
	}
	built := time.tick_since(build_start)

	fmt.printf(
		"%s: %d variables, %d clauses, %d sums, built in %.2f s\n",
		"counter" if counter else "native",
		m.formula.num_vars,
		len(m.formula.clauses),
		len(m.formula.linears),
		time.duration_seconds(built),
	)

	solve_start := time.tick_now()
	result, solution, broken := loki.model_explain(&m)
	defer delete(solution)
	defer delete(broken)
	fmt.printf(
		"result: %v in %.2f s\n",
		result,
		time.duration_seconds(time.tick_since(solve_start)),
	)
	if result == .Unsat {
		fmt.println("these rules clash:")
		for name in broken {
			fmt.printf("  %s\n", name)
		}
		return
	}

	fewest, most := DAYS, 0
	for d in 0 ..< DOCTORS {
		count := 0
		for n in 0 ..< DAYS {
			if loki.lit_is_true(works[d][n], solution) {
				count += 1
			}
		}
		fewest = min(fewest, count)
		most = max(most, count)
	}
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
