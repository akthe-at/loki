package makespan

import loki "../.."
import "core:fmt"
import "core:os"

main :: proc() {
	m: loki.Model
	defer loki.model_destroy(&m)
	durations := [2][3]int{{2, 4, 3}, {3, 2, 2}}
	ends: [2][3]loki.Int_Var
	last: [2]loki.Int_Var
	for chain, i in durations {
		for duration, j in chain {
			end := loki.new_int_var(&m, 0, 20)
			ends[i][j] = end
			if j == 0 {
				loki.add_clause(&m, loki.int_ge(&m, end, duration))
			} else {
				loki.add_int_linear(&m, {end, ends[i][j - 1]}, {1, -1}, .Ge, duration)
			}
		}
		last[i] = ends[i][len(chain) - 1]
	}
	makespan := loki.new_int_var(&m, 0, 20)
	loki.add_max_equality(&m, makespan, last[:])
	result, cost, solution := loki.model_minimize(&m, {vars = {makespan}})
	defer delete(solution)
	if result != .Sat {
		fmt.eprintln("solve failed:", result)
		os.exit(1)
	}
	fmt.println("makespan:", cost)
	latest := 0
	for chain, i in durations {
		previous := 0
		for duration, j in chain {
			end := loki.int_value(&m, ends[i][j], solution)
			if end < previous + duration {
				fmt.eprintln("check FAILED: invalid chain")
				os.exit(1)
			}
			previous = end
		}
		latest = max(latest, previous)
	}
	if latest != cost || cost != 9 {
		fmt.eprintln("check FAILED: wrong makespan")
		os.exit(1)
	}
	fmt.println("check: ok")
}
