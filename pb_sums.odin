package loki

import "core:slice"

// Each component has a single normalized sum with one or two bounds.
// Rows on the same variables can share a table only when their terms
// coincide, or every literal is complemented with identical weights.
@(private)
PB_Sum :: struct {
	row:                Linear,
	total, lo, hi, gcd: int,
}

@(private)
pb_sums :: proc(rows: []Linear, n: int, sums: ^[dynamic]PB_Sum) -> bool {
	owner := make([]int, n)
	defer delete(owner)
	for row in rows {
		if len(row.lits) == 0 || row.k < 0 {return false}
		id := owner[lit_var(row.lits[0])]
		if id == 0 {
			group := PB_Sum {
				row = row,
				hi  = row.k,
			}
			for w, k in row.weights {
				j := lit_var(row.lits[k])
				if owner[j] != 0 {return false}
				owner[j] = len(sums^) + 1
				group.total += w
				group.gcd = int(lp_gcd(i128(group.gcd), i128(w)))
			}
			append(sums, group)
			continue
		}
		group := &sums^[id - 1]
		if len(group.row.lits) != len(row.lits) {return false}
		flip := group.row.lits[0] != row.lits[0]
		for l, k in row.lits {
			expected := lit_not(l) if flip else l
			if expected != group.row.lits[k] ||
			   row.weights[k] != group.row.weights[k] {return false}
		}
		if flip {
			group.lo = max(group.lo, group.total - row.k)
		} else {
			group.hi = min(group.hi, row.k)
		}
	}
	// A table has one cost per sum and one reconstruction bit per item
	// and sum. Decline the whole method before allocating a large table.
	budget := 2_000_000
	for &group in sums^[:] {
		group.lo = (group.lo + group.gcd - 1) / group.gcd
		group.hi /= group.gcd
		if group.hi > 65535 {return false}
		budget -= (group.hi + 1) * len(group.row.lits)
		if budget < 0 {return false}
	}
	return true
}

// Minimize incremental cost at each reachable exact sum. Scanning downward
// makes each item usable at most once. All increments together are bounded
// by the checked objective span. Unreachable costs are never added.
@(private)
pb_sum_solve :: proc(t: ^PB_Tree, group: ^PB_Sum, objective: []int, bits: []bool) -> Result {
	if group.lo > group.hi {return .Unsat}
	width := group.hi + 1
	best := make([]int, width)
	defer delete(best)
	slice.fill(best[1:], max(int))
	take := make([]bool, width * len(group.row.lits))
	defer delete(take)
	top := 0
	for l, i in group.row.lits {
		if pb_interrupt(t) {return .Unknown}
		a := objective[lit_var(l)]
		delta := -a if lit_is_neg(l) else a
		w := group.row.weights[i] / group.gcd
		if w >= width {continue}
		top = min(group.hi, top + w)
		t.search.deterministic_time += f64(top - w + 1) * SEARCH_WORK_SECONDS
		for k := top; k >= w; k -= 1 {
			prev := best[k - w]
			if prev != max(int) && prev + delta < best[k] {
				best[k] = prev + delta
				take[i * width + k] = true
			}
		}
	}
	at := group.lo
	for k in group.lo ..= group.hi {if best[k] < best[at] {at = k}}
	if best[at] == max(int) {return .Unsat}
	for i := len(group.row.lits) - 1; i >= 0; i -= 1 {
		l := group.row.lits[i]
		chosen := take[i * width + at]
		bits[lit_var(l)] = chosen != lit_is_neg(l)
		if chosen {at -= group.row.weights[i] / group.gcd}
	}
	assert(at == 0)
	return .Sat
}

// Components have disjoint variables and a separable objective. Adding their
// individual minima and optimizing free variables therefore gives a global
// optimum. A stopped table yields no proof, even if a hint was feasible.
@(private)
pb_independent :: proc(
	t: ^PB_Tree,
	hints: []Literal,
	sums: []PB_Sum,
) -> (
	PB_Route,
	Result,
	int,
	[]bool,
) {
	n := int(t.f.num_vars)
	bits := make([]bool, n)
	defer delete(bits)
	objective := make([]int, n)
	defer delete(objective)
	constant := pb_objective(t.goal, objective)
	t.search.bound = t.sign * constant
	for a in objective {t.search.bound += t.sign * min(0, a)}
	for l in hints {bits[lit_var(l)] = !lit_is_neg(l)}
	pb_offer(t, bits)
	for a, j in objective {bits[j] = a < 0}
	for &group in sums {
		switch pb_sum_solve(t, &group, objective, bits) {
		case .Unknown:
			return pb_finish(t, false)
		case .Unsat:
			assert(t.best == nil)
			return pb_finish(t, true)
		case .Sat:
		}
	}
	// An invalid reconstruction must never certify infeasibility
	// or promote a suboptimal hint.
	if !formula_satisfied(t.f, bits) {return pb_finish(t, false)}
	pb_offer(t, bits)
	return pb_finish(t, true)
}
