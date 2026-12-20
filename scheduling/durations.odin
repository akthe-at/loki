package scheduling

import loki ".."

// A pattern counts short, regular and long shifts. Each feasible assignment
// contributes one pattern per worker, summing to the same released totals.
Pattern :: [3]int
pattern_index :: proc(v: Pattern, total: Pattern) -> int {
	return (v[0] * (total[1] + 1) + v[1]) * (total[2] + 1) + v[2]
}

durations :: proc(m: ^loki.Model, b: ^Release, x: ^Choices) {
	if b.size != 4 {return}
	total: Pattern
	kinds: [32]int
	for &j, i in b.jobs[:b.n] {
		h := int(j.load[0])
		if h != 6 && h != 9 && h != 12 {return}
		kinds[i] = (h - 6) / 3
		total[kinds[i]] += 1
	}
	domains: [4][dynamic]Pattern
	defer {for &domain in domains {delete(domain)}}
	for &domain, p in domains {
		available: Pattern
		hours, count := 0, 0
		for &j, i in b.jobs[:b.n] {
			if j.points[p] >= 0 {available[kinds[i]] += 1}
			if int(j.owner) == p {hours += int(j.load[0]); count += 1}
		}
		for a in 0 ..= available[0] {
			for d in 0 ..= available[1] {
				for c in 0 ..= available[2] {
					dn := a + d + c - count
					dh := 6 * a + 9 * d + 12 * c - hours
					if dn >= -int(b.slack[p][1][0]) &&
					   dn <= int(b.slack[p][1][1]) &&
					   dh >= -int(b.slack[p][0][0]) &&
					   dh <= int(b.slack[p][0][1]) {
						append(&domain, Pattern{a, d, c})
					}
				}
			}
		}
	}
	// These are redundant rows. Skip the optional join on very loose bands.
	if len(domains[0]) * len(domains[1]) + len(domains[2]) * len(domains[3]) > 32000 {return}
	pairs: [2][1600]bool // product of three (count+1) factors, total <= 32
	for &side, k in pairs {
		for a in domains[2 * k] {
			for d in domains[2 * k + 1] {
				v := a + d
				if v[0] <= total[0] &&
				   v[1] <= total[1] &&
				   v[2] <= total[2] {side[pattern_index(v, total)] = true}
			}
		}
	}
	for &domain, p in domains {
		low, high: [8]int
		for &v in low {v = 33}
		for a in domain {
			supported := false
			for d in domains[p ~ 1] {
				left := total - a - d
				if left[0] >= 0 &&
				   left[1] >= 0 &&
				   left[2] >= 0 &&
				   pairs[1 - p / 2][pattern_index(left, total)] {
					supported = true
					break
				}
			}
			if !supported {continue}
			for mask in 1 ..= 7 {
				n := 0
				for c, k in a {if mask & (1 << uint(k)) != 0 {n += c}}
				low[mask], high[mask] = min(low[mask], n), max(high[mask], n)
			}
		}
		for mask in 1 ..= 7 {
			lits: [32]loki.Literal
			n := 0
			for &j, i in b.jobs[:b.n] {
				if j.points[p] >= 0 &&
				   mask & (1 << uint(kinds[i])) != 0 {lits[n] = x[i][p]; n += 1}
			}
			if low[mask] > 0 {loki.add_linear(m, lits[:n], nil, .Ge, low[mask])}
			if high[mask] < n {loki.add_linear(m, lits[:n], nil, .Le, high[mask])}
		}
	}
}
