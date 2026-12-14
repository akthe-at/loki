package main

import loki "../.."

// The tiny contract uses slot-major assignment IDs, A/B/C on each of three
// days. The OPB supplies the hard rules and negative coverage objective.
fairness_range :: proc(m: ^loki.Model, targets: bool) -> (loki.Int_Var, loki.Int_Var) {
	loads, misses: [3]loki.Int_Var
	for target, p in ([3]int{1, 2, 0}) {
		work: [3]loki.Literal
		for i in 0 ..< 3 {work[i] = loki.lit_from_dimacs(3 * i + p + 1)}
		loads[p] = loki.new_int_var(m, 0, 3)
		loki.add_mixed_linear(m, work[:], nil, {loads[p]}, {-1}, .Eq, 0)
		if targets {
			delta := loki.new_int_var(m, -3, 3)
			loki.add_int_linear(m, {delta, loads[p]}, {1, -1}, .Eq, -target)
			misses[p] = loki.new_int_var(m, 0, 3)
			loki.add_abs_equality(m, misses[p], delta)
		}
	}
	high := loki.new_int_var(m, 0, 3)
	low := loki.new_int_var(m, 0, 0 if targets else 3)
	if targets {
		loki.add_max_equality(m, high, misses[:])
	} else {
		loki.add_max_equality(m, high, loads[:])
		loki.add_min_equality(m, low, loads[:])
	}
	return high, low
}
