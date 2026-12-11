package assignment

import loki "../.."
import "core:fmt"
import "core:os"
import "core:slice"

main :: proc() {
	m: loki.Model
	defer loki.model_destroy(&m)

	// Each simultaneous job can use only the listed workers.
	eligible := [3][]int{{1, 2}, {1, 2}, {1, 2, 3}}
	jobs: [3]loki.Int_Var
	for workers, i in eligible {
		jobs[i] = loki.new_int_var_from_values(&m, workers)
	}
	loki.add_all_different(&m, jobs[:])

	result, solution := loki.model_solve(&m)
	defer delete(solution)
	if result != .Sat {
		fmt.eprintln("solve failed:", result)
		os.exit(1)
	}

	assigned: [3]int
	for job, i in jobs {
		worker := loki.int_value(&m, job, solution)
		if !slice.contains(eligible[i], worker) || slice.contains(assigned[:i], worker) {
			fmt.eprintln("check FAILED: invalid assignment for job", i + 1)
			os.exit(1)
		}
		assigned[i] = worker
		fmt.printf("job %d: worker %d\n", i + 1, worker)
	}
	fmt.println("check: ok")
}
