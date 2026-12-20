// Private in-process adapter for the experimental Boolean tree.
package packed

import loki "../../.."
import "base:runtime"
import "core:time"

// Match the OPB reader, including its extraction of disjunctions.
add_side :: proc(m: ^loki.Model, lits: []loki.Literal, weights: []int, rhs: int) {
	clause := rhs >= 1
	for w in weights {clause &&= w >= rhs}
	if clause {
		loki.add_clause(m, ..lits)
	} else {
		loki.add_linear(m, lits, weights, .Ge, rhs)
	}
}

// Layout: n objective coefficients, n hint flags, then rows of
// (length, lower, upper, variable IDs..., coefficients...). The caller
// owns the input and output buffers. No state survives a call.
@(export)
run_packed :: proc "c" (data: [^]i32, length, n: i32, ns: i64, out: [^]i64) -> i32 {
	context = runtime.default_context()
	start := time.tick_now()
	if n < 1 || n > 128 || ns <= 0 || length < 2 * n {return -1}
	input := data[:length]
	m: loki.Model
	defer loki.model_destroy(&m)
	vars, lits: [128]loki.Literal
	costs, weights: [128]int
	for i in 0 ..< int(n) {
		vars[i] = loki.new_bool_var(&m)
		costs[i] = -int(input[i])
		if input[int(n) + i] != 0 {loki.add_hint(&m, vars[i], true)}
	}
	pos := 2 * int(n)
	for pos < len(input) {
		if len(input) - pos < 3 {return -1}
		k, lo, hi := int(input[pos]), int(input[pos + 1]), int(input[pos + 2])
		pos += 3
		if k < 0 || k > int(n) || pos + 2 * k > len(input) {return -1}
		low, high := 0, 0
		for j in 0 ..< k {
			id := input[pos + j]
			if id < 0 || id >= n {return -1}
			lits[j] = vars[id]
			w := int(input[pos + k + j])
			low += min(w, 0)
			high += max(w, 0)
			weights[j] = w
		}
		if lo > low {add_side(&m, lits[:k], weights[:k], lo)}
		if hi < high {
			for &w in weights[:k] {w = -w}
			add_side(&m, lits[:k], weights[:k], -hi)
		}
		pos += 2 * k
	}
	goal := loki.Goal {
		lits    = vars[:n],
		weights = costs[:n],
	}
	s := loki.Search {
		time_limit = time.Duration(ns),
	}
	begin := time.tick_now()
	result, cost, bits := loki.experimental_pb(&m, goal, &s)
	defer delete(bits)
	out[0] = i64(time.tick_diff(start, begin))
	out[1] = i64(time.tick_since(begin))
	out[2] = i64(s.lp_time)
	out[3] = i64(s.decisions)
	if result == .Unsat {return 3}
	if result == .Unknown {return 0}
	out[4] = -i64(cost)
	out[5] = -i64(s.bound)
	for bit, i in bits[:n] {out[6 + i] = i64(bit)}
	return 2 if s.optimal else 1
}
