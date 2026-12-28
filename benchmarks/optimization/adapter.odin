// Private bridge to the same Model and Search calls as an Odin application.
// Python owns the input, answer and report. No file I/O inside the timer.
package optimization

import loki "../.."
import "base:runtime"
import "core:time"

#assert(size_of(int) == 8)

Report :: struct {
	status, route:                   cstring,
	value, bound:                    int,
	setup_ns, elapsed_ns:            int,
	first_ns, last_ns:               int,
	decisions, conflicts, solutions: int,
	rows:                            int,
}

Trace :: struct {
	start: time.Tick,
	last:  int,
}

record :: proc(data: rawptr, _: []int) {
	t := (^Trace)(data)
	t.last = int(time.tick_since(t.start))
}

// Both groups are in original ID order. Split out the integer terms only
// for rows that actually contain them. No extra encoding of Boolean sums.
add_row :: proc(
	m: ^loki.Model,
	x: []loki.Literal,
	y: []loki.Int_Var,
	ids, coefficients: []int,
	lo, hi: int,
) {
	lits: [dynamic]loki.Literal
	weights: [dynamic]int
	vars: [dynamic]loki.Int_Var
	coefs: [dynamic]int
	defer delete(lits)
	defer delete(weights)
	defer delete(vars)
	defer delete(coefs)
	for id, i in ids {
		if id < len(x) {
			append(&lits, x[id])
			append(&weights, coefficients[i])
		} else {
			append(&vars, y[id - len(x)])
			append(&coefs, coefficients[i])
		}
	}
	for op in ([]loki.Linear_Op{.Ge, .Le}) {
		k := lo if op == .Ge else hi
		if len(vars) == 0 {
			loki.add_linear(m, lits[:], weights[:], op, k)
		} else {
			loki.add_mixed_linear(m, lits[:], weights[:], vars[:], coefs[:], op, k)
		}
	}
}

@(export)
optimization_solve :: proc "c" (
	input: [^]int,
	size, ms, maximize, auto, trace: int,
	output: [^]int,
	report: ^Report,
) {
	context = runtime.default_context()
	start := time.tick_now()
	m: loki.Model
	defer loki.model_destroy(&m)
	data := input[:size]
	nb, ni := data[0], data[1]
	x := make([]loki.Literal, nb)
	y := make([]loki.Int_Var, ni)
	defer delete(x)
	defer delete(y)
	for &v in x {v = loki.new_bool_var(&m)}
	for &v, i in y {v = loki.new_int_var(&m, data[2 + 2 * i], data[3 + 2 * i])}
	data = data[2 + 2 * ni:]
	goal := loki.Goal {
		lits    = x,
		weights = data[:nb],
		vars    = y,
		coefs   = data[nb:nb + ni],
	}
	data = data[nb + ni:]
	for len(data) > 0 {
		lo, hi, k := data[0], data[1], data[2]
		data = data[3:]
		add_row(&m, x, y, data[:k], data[k:2 * k], lo, hi)
		data = data[2 * k:]
	}
	report.rows = len(m.formula.linears) + len(m.formula.clauses) + len(m.formula.int_linears)
	s := loki.Search {
		time_limit    = time.Duration(ms) * time.Millisecond,
		seed          = 1,
		binary_search = .Auto if auto != 0 else .Default,
	}
	t: Trace
	if trace != 0 {
		s.on_solution = record
		s.data = &t
	}
	when #config(LOKI_PB_PROFILE, false) {loki.benchmark_pb_route = "ordinary"}
	solve := loki.model_maximize if maximize != 0 else loki.model_minimize
	report.setup_ns = int(time.tick_since(start))
	t.start = time.tick_now()
	result, cost, bits := solve(&m, goal, search = &s)
	report.elapsed_ns = int(time.tick_since(t.start))
	defer delete(bits)
	report.route = "unobserved"
	when #config(LOKI_PB_PROFILE, false) {report.route = loki.benchmark_pb_route}
	report.value, report.bound = cost, s.bound
	report.first_ns, report.last_ns = int(s.first_incumbent_time), t.last
	report.decisions, report.conflicts, report.solutions = s.decisions, s.conflicts, s.solutions
	switch result {
	case .Unknown:
		report.status = "unknown"
	case .Unsat:
		report.status = "infeasible"
	case .Sat:
		report.status = "optimal" if s.optimal else "feasible"
		for bit, i in bits[:nb] {output[i] = int(bit)}
		for v, i in y {output[nb + i] = loki.int_value(&m, v, bits)}
	}
}
