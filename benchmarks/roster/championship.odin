package main

import loki "../.."
import "core:os"
import "core:strconv"
import "core:strings"

Choice :: struct {
	literal:   loki.Literal,
	saved, lp: bool,
}

trace :: proc(data: rawptr, l: loki.Literal, saved, lp: bool) {
	r := (^Recorder)(data)
	append(&r.trace, Choice{l, saved, lp})
}

// First line is a cost per assignment ID. Each remaining line is a
// contractual target followed by the assignment IDs counted toward it.
ranked :: proc(m: ^loki.Model, coverage: loki.Goal, path: string, spread: bool) -> [3]loki.Goal {
	bytes, err := os.read_entire_file(path, context.allocator)
	assert(err == nil)
	defer delete(bytes)
	rest := string(bytes)
	n := len(coverage.lits)
	costs := make([]int, n)
	counts: [dynamic]loki.Int_Var
	defer delete(counts)
	first := true
	for line in strings.split_lines_iterator(&rest) {
		if len(line) == 0 {continue}
		words := strings.split(line, " ")
		defer delete(words)
		if first {
			assert(len(words) == n)
			for word, i in words {
				w, ok := strconv.parse_int(word)
				assert(ok)
				costs[i] = w
			}
			first = false
			continue
		}
		target, ok := strconv.parse_int(words[0])
		assert(ok)
		lits := make([]loki.Literal, len(words) - 1)
		defer delete(lits)
		for word, i in words[1:] {
			id, valid := strconv.parse_int(word)
			assert(valid && id >= 1 && id <= n)
			lits[i] = loki.lit_from_dimacs(id)
		}
		bound := max(len(lits), target)
		load := loki.new_int_var(m, 0, bound)
		loki.add_mixed_linear(m, lits, nil, {load}, {-1}, .Eq, 0)
		if !spread {
			delta := loki.new_int_var(m, -bound, bound)
			loki.add_int_linear(m, {delta, load}, {1, -1}, .Eq, -target)
			load = loki.new_int_var(m, 0, bound)
			loki.add_abs_equality(m, load, delta)
		}
		append(&counts, load)
	}
	high := loki.new_int_var(m, 0, n)
	low := loki.new_int_var(m, 0, n if spread else 0)
	loki.add_max_equality(m, high, counts[:])
	if spread {loki.add_min_equality(m, low, counts[:])}
	fair := loki.Goal {
		vars  = make([]loki.Int_Var, 2),
		coefs = make([]int, 2),
	}
	fair.vars[0], fair.vars[1] = high, low
	fair.coefs[0], fair.coefs[1] = 1, -1
	return {coverage, fair, {lits = coverage.lits, weights = costs}}
}
