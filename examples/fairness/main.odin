package fairness

import loki "../.."
import "core:fmt"
import "core:os"

// Four doctors cover 28 nights, one doctor a night, never two nights in a
// row, and not on the nights they asked off. Which roster is fairest?
//
//	odin run examples/fairness              (smallest gap between most and fewest nights)
//	odin run examples/fairness -- --targets (closest to each doctor's own target)
//
// The doctors, nights off and targets are made up.
NIGHTS :: 28

Doctor :: struct {
	name:   string,
	off:    []int, // nights asked off, from 0
	target: int, // nights this doctor should work, for --targets
}

main :: proc() {
	targets := len(os.args) > 1 && os.args[1] == "--targets"
	doctors := []Doctor {
		{"A", {0, 1, 2, 3, 4, 5, 6}, 9},
		{"B", {10, 11, 12, 20}, 9},
		{"C", {}, 8},
		{"D", {12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27}, 4}, // part time
	}

	m: loki.Model
	defer loki.model_destroy(&m)

	works := make([][NIGHTS]loki.Literal, len(doctors)) // works[d][n]: doctor d works night n
	defer delete(works)
	nights := make([]loki.Int_Var, len(doctors)) // how many nights each doctor works
	defer delete(nights)

	for doc, d in doctors {
		for n in 0 ..< NIGHTS {
			works[d][n] = loki.new_bool_var(&m)
		}
		for n in doc.off {
			loki.add_clause(&m, loki.lit_not(works[d][n]))
		}
		for n in 1 ..< NIGHTS {
			loki.add_clause(&m, loki.lit_not(works[d][n - 1]), loki.lit_not(works[d][n]))
		}
		// nights[d] = the number of nights d works
		nights[d] = loki.new_int_var(&m, 0, NIGHTS)
		loki.add_mixed_linear(&m, works[d][:], nil, {nights[d]}, {-1}, .Eq, 0)
	}
	cover := make([]loki.Literal, len(doctors))
	defer delete(cover)
	for n in 0 ..< NIGHTS {
		for d in 0 ..< len(doctors) {
			cover[d] = works[d][n]
		}
		loki.add_exactly_one(&m, cover)
	}

	goal: loki.Goal
	if targets {
		// miss[d] = |nights[d] - target|, and the worst miss is the goal
		miss := make([]loki.Int_Var, len(doctors))
		defer delete(miss)
		for doc, d in doctors {
			diff := loki.new_int_var(&m, -NIGHTS, NIGHTS)
			loki.add_int_linear(&m, {diff, nights[d]}, {1, -1}, .Eq, -doc.target)
			miss[d] = loki.new_int_var(&m, 0, NIGHTS)
			loki.add_abs_equality(&m, miss[d], diff)
		}
		worst := loki.new_int_var(&m, 0, NIGHTS)
		loki.add_max_equality(&m, worst, miss)
		goal = {
			vars = {worst},
		}
	} else {
		// the gap between the most and the fewest nights anyone works
		most := loki.new_int_var(&m, 0, NIGHTS)
		fewest := loki.new_int_var(&m, 0, NIGHTS)
		loki.add_max_equality(&m, most, nights)
		loki.add_min_equality(&m, fewest, nights)
		goal = {
			vars  = {most, fewest},
			coefs = {1, -1},
		}
	}

	result, cost, solution := loki.model_minimize(&m, goal)
	defer delete(solution)
	fmt.println("result:", result)
	if result != .Sat {
		return
	}
	fmt.println("worst miss from target:" if targets else "gap, most - fewest:", cost)

	// Check the answer by counting, without asking the solver.
	most, fewest, worst := 0, NIGHTS, 0
	for doc, d in doctors {
		count := 0
		fmt.printf("  %s ", doc.name)
		for n in 0 ..< NIGHTS {
			on := loki.lit_is_true(works[d][n], solution)
			count += 1 if on else 0
			fmt.print("#" if on else ".")
		}
		fmt.printf("  %2d nights", count)
		if targets {
			fmt.printf(" (target %d)", doc.target)
		}
		fmt.println()
		most, fewest = max(most, count), min(fewest, count)
		worst = max(worst, abs(count - doc.target))
	}
	if (targets ? worst : most - fewest) != cost {
		fmt.eprintln("check FAILED: the counts don't give the cost")
		os.exit(1)
	}
	fmt.println("check: ok")
}
