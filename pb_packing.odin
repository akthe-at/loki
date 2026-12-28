package loki

import "core:slice"

// Independent capacity constraints coupled by disjoint exactly-one groups.
// Relax each group with a price. The remaining knapsacks supply a bound
// for each suffix of groups and each possible amount of free capacity.
@(private)
PB_PACK_WIDTH :: 16
@(private)
PB_PACK_GROUPS :: 64
@(private)
PB_PACK_SCALE :: 128

@(private)
PB_Item :: struct {
	lit:         Literal,
	bin, weight: int,
	group, pos:  int,
	loss:        int,
}

@(private)
PB_Group :: struct {
	items:              [PB_PACK_WIDTH]int,
	excludes:           [PB_PACK_WIDTH]u32,
	count, price, step: int,
	minimum, priority:  int,
}

@(private)
PB_Bin :: struct {
	start, left: int,
}

@(private)
PB_Packing :: struct {
	tree:        ^PB_Tree,
	items:       []PB_Item,
	groups:      [dynamic]PB_Group,
	bins:        [dynamic]PB_Bin,
	width, base: int,
	slack:       int,
	table:       []int,
	bits:        []bool,
}

@(private)
pb_pack_unit :: proc(row: Linear) -> bool {
	if row.k != 1 && row.k != len(row.lits) - 1 {return false}
	for w in row.weights {if w != 1 {return false}}
	return true
}

// The capacity row defines the literal for choosing each item. Read
// at-least-one rows first, then check that every pair in each group
// is excluded. No additional constraints may be left over.
@(private)
pb_pack_group :: proc(p: ^PB_Packing, lits: []Literal, clause: bool) -> bool {
	if len(lits) < 2 || len(lits) > PB_PACK_WIDTH || len(p.groups) >= PB_PACK_GROUPS {return false}
	g := PB_Group {
		count = len(lits),
	}
	for l, i in lits {
		id := int(lit_var(l))
		item := &p.items[id]
		if item.group != 0 || item.lit != (l if clause else lit_not(l)) {return false}
		item.group, item.pos = len(p.groups) + 1, i
		g.items[i] = id
	}
	append(&p.groups, g)
	return true
}

@(private)
pb_pack_exclude :: proc(p: ^PB_Packing, lits: []Literal, clause: bool) -> bool {
	if len(lits) < 2 || clause && len(lits) != 2 {return false}
	owner := p.items[lit_var(lits[0])].group
	if owner == 0 {return false}
	g := &p.groups[owner - 1]
	mask: u32
	for l in lits {
		item := &p.items[lit_var(l)]
		if item.group != owner || item.lit != (lit_not(l) if clause else l) {return false}
		bit := u32(1) << uint(item.pos)
		if mask & bit != 0 {return false}
		mask |= bit
	}
	for l in lits {g.excludes[p.items[lit_var(l)].pos] |= mask}
	return true
}

@(private)
pb_pack_shape :: proc(p: ^PB_Packing, f: Formula) -> bool {
	n := 0
	for row in f.linears {
		if len(row.lits) == 0 || row.k < 0 || len(row.enforcement) > 0 {return false}
		if len(row.weights) != len(row.lits) {return false}
		if pb_pack_unit(row) {continue}
		if len(p.bins) >= PB_PACK_WIDTH {return false}
		d := row.weights[0]
		for w in row.weights {
			if w <= 0 {return false}
			d = int(lp_gcd(i128(d), i128(w)))
		}
		cap := row.k / d
		if cap > 2048 {return false}
		for l, j in row.lits {
			item := &p.items[lit_var(l)]
			if item.weight != 0 {return false}
			// An item heavier than the whole capacity can never fit.
			item.lit, item.bin, item.weight = l, len(p.bins), min(cap + 1, row.weights[j] / d)
			n += 1
		}
		append(&p.bins, PB_Bin{start = p.width, left = cap})
		p.width += cap + 1
		p.slack += cap
	}
	if n != len(p.items) {return false}

	// Normalized linear rows bound the sum of true literals from
	// above. Clause literals have the opposite convention.
	for row in f.linears {
		if !pb_pack_unit(row) {continue}
		l := row.lits[0]
		if p.items[lit_var(l)].lit != l {
			if row.k != len(row.lits) - 1 || !pb_pack_group(p, row.lits, false) {return false}
		}
	}
	for clause in f.clauses {
		if len(clause) == 0 {return false}
		l := clause[0]
		if p.items[lit_var(l)].lit == l && !pb_pack_group(p, clause, true) {return false}
	}
	if len(p.groups) == 0 || (len(p.groups) + 1) * p.width > 524288 {return false}
	for item in p.items {if item.group == 0 {return false}}
	for row in f.linears {
		if !pb_pack_unit(row) {continue}
		l := row.lits[0]
		if p.items[lit_var(l)].lit == l {
			if row.k != 1 || !pb_pack_exclude(p, row.lits, false) {return false}
		}
	}
	for clause in f.clauses {
		l := clause[0]
		if p.items[lit_var(l)].lit != l && !pb_pack_exclude(p, clause, true) {return false}
	}
	for &g in p.groups {
		for mask in g.excludes[:g.count] {
			if mask != (u32(1) << uint(g.count)) - 1 {return false}
		}
	}
	return true
}

// Write cost as base + sum of nonnegative losses, one selected per
// group. In units of 1/128, the largest initial price is bounded by
// 2050 * 128 * 1e9 (weight <= 2049 plus the loss). Across 32 updates
// it can rise by at most 32 * 128 * 1e9. Even 64 groups in 16 bins
// with these prices fit in a signed 64-bit sum.
@(private)
pb_pack_costs :: proc(p: ^PB_Packing) -> bool {
	objective := make([]int, len(p.items))
	defer delete(objective)
	p.base = pb_objective(p.tree.goal, objective)
	for &item, j in p.items {
		item.loss = objective[j]
		if lit_is_neg(item.lit) {
			p.base += objective[j]
			item.loss = -item.loss
		}
	}
	for &g in p.groups {
		low, high := max(int), min(int)
		g.minimum = max(int)
		for id in g.items[:g.count] {
			g.minimum = min(g.minimum, p.items[id].weight)
			low = min(low, p.items[id].loss)
			high = max(high, p.items[id].loss)
		}
		if high - low > 1_000_000_000 {return false}
		p.base += low
		p.slack -= g.minimum
		for id in g.items[:g.count] {
			p.items[id].loss -= low
		}
		g.step = max(PB_PACK_SCALE, (high - low) * PB_PACK_SCALE / 4)
	}
	return true
}

// Start with a shared price per unit of capacity. At a given price,
// take the cheapest adjusted item in each group. Their total weight
// is nonincreasing in the price. The table certifies the final bound
// for any prices, even if a tie jumps past the available capacity.
@(private)
pb_pack_price :: proc(p: ^PB_Packing) {
	lo, hi := 0, 0
	for item in p.items {hi = max(hi, item.loss * PB_PACK_SCALE)}
	for lo <= hi {
		price := (lo + hi) / 2
		left := p.slack
		for &g in p.groups {
			weight := 0
			g.price = max(int)
			for id in g.items[:g.count] {
				item := &p.items[id]
				value := item.loss * PB_PACK_SCALE + price * item.weight
				if value < g.price {weight, g.price = item.weight, value}
			}
			left -= weight - g.minimum
		}
		p.tree.search.deterministic_time += f64(len(p.items)) * SEARCH_WORK_SECONDS
		if left < 0 {lo = price + 1} else {hi = price - 1}
	}
}

// For a group g, add price[g] * (1 - sum(x[g])) to the scaled loss.
// This is zero for every feasible assignment. Now allow the group to
// choose once per bin instead of exactly once overall. In each bin,
// store the most savings (price - scaled loss) from each suffix.
// All transitions for a group read only the following suffix.
@(private)
pb_pack_table :: proc(p: ^PB_Packing) -> (bound: int, ok: bool) {
	for k := len(p.groups) - 1; k >= 0; k -= 1 {
		if pb_interrupt(p.tree) {return 0, false}
		g := &p.groups[k]
		row := p.table[k * p.width:][:p.width]
		next := p.table[(k + 1) * p.width:][:p.width]
		copy(row, next)
		bound += g.price
		work := p.width
		for id in g.items[:g.count] {
			item := &p.items[id]
			gain := g.price - item.loss * PB_PACK_SCALE
			bin := p.bins[item.bin]
			if gain <= 0 || item.weight > bin.left {continue}
			work += bin.left + 1 - item.weight
			for c in bin.start + item.weight ..= bin.start + bin.left {
				row[c] = max(row[c], next[c - item.weight] + gain)
			}
		}
		p.tree.search.deterministic_time += f64(work) * SEARCH_WORK_SECONDS
	}
	for bin in p.bins {bound -= p.table[bin.start + bin.left]}
	return bound, true
}

// Trace one optimum per relaxed bin. Missing choices increase a
// group's price. Duplicated choices reduce it. Only the table values
// certify bounds, so ties and step sizes cannot affect correctness.
@(private)
pb_pack_update :: proc(p: ^PB_Packing, pass: int) {
	left: [PB_PACK_WIDTH]int
	for bin, i in p.bins {left[i] = bin.left}
	for &g, k in p.groups {
		row := p.table[k * p.width:][:p.width]
		next := p.table[(k + 1) * p.width:][:p.width]
		seen: [PB_PACK_WIDTH]bool
		count := 0
		for id in g.items[:g.count] {
			item := &p.items[id]
			i := item.bin
			if seen[i] || item.weight > left[i] {continue}
			c := p.bins[i].start + left[i]
			gain := g.price - item.loss * PB_PACK_SCALE
			if row[c] > next[c] && row[c] == next[c - item.weight] + gain {
				left[i] -= item.weight
				seen[i] = true
				count += 1
			}
		}
		step := max(1, g.step * 32 / (32 + pass * pass))
		g.price = max(0, g.price + (1 - count) * step)
	}
}

// For a first witness, prefer items that use a small share of the
// remaining capacity. Choose the group that would lose the most if
// its first choice stopped fitting. Only pb_offer can accept a witness.
@(private)
pb_pack_start :: proc(p: ^PB_Packing) {
	left: [PB_PACK_WIDTH]int
	for bin, i in p.bins {left[i] = bin.left}
	assigned: [PB_PACK_GROUPS]bool
	for _ in p.groups {
		if pb_interrupt(p.tree) {return}
		choice, priority := -1, -1
		for &g, k in p.groups {
			if assigned[k] {continue}
			id, low, second := -1, max(int), max(int)
			for j in g.items[:g.count] {
				item := &p.items[j]
				c := left[item.bin]
				if item.weight > c {continue}
				ratio := item.weight * 65536 / c
				if ratio < low {
					id, second, low = j, low, ratio
				} else {
					second = min(second, ratio)
				}
			}
			if id < 0 {return}
			if second - low > priority {choice, priority = id, second - low}
		}
		p.tree.search.deterministic_time += f64(len(p.items)) * SEARCH_WORK_SECONDS
		item := &p.items[choice]
		assigned[item.group - 1] = true
		left[item.bin] -= item.weight
		p.bits[choice] = !lit_is_neg(item.lit)
	}
	pb_offer(p.tree, p.bits)
}

// An alternative costs its own loss plus the savings it displaces in
// one bin. Try the groups with the largest gap between their two best
// alternatives first. These estimates never participate in a cutoff.
@(private)
pb_pack_order :: proc(p: ^PB_Packing) {
	for &g in p.groups {
		first, second := max(int), max(int)
		for id in g.items[:g.count] {
			item := &p.items[id]
			bin := p.bins[item.bin]
			if item.weight > bin.left {continue}
			c := bin.start + bin.left
			value := item.loss * PB_PACK_SCALE + p.table[c] - p.table[c - item.weight]
			if value < first {
				second, first = first, value
			} else {
				second = min(second, value)
			}
		}
		g.priority = second - first
	}
	// Item group indices are used only during recognition and the initial witness.
	slice.stable_sort_by(
		p.groups[:],
		proc(a, b: PB_Group) -> bool {return a.priority > b.priority},
	)
}

@(private)
pb_pack_cut :: proc(p: ^PB_Packing, bound: int) -> bool {
	t := p.tree
	return t.best != nil && bound > (t.cost - p.base - 1) * PB_PACK_SCALE
}

// The bound includes already selected losses. Moving to the next suffix
// removes this group's price. Each alternative then changes just one bin.
@(private)
pb_pack_visit :: proc(p: ^PB_Packing, depth, bound, slack: int) -> bool {
	t := p.tree
	if pb_interrupt(t) {return false}
	if pb_pack_cut(p, bound) {return true}
	if depth == len(p.groups) {
		pb_offer(t, p.bits)
		return !pb_interrupt(t) && t.best != nil && (t.cost - p.base) * PB_PACK_SCALE == bound
	}
	g := &p.groups[depth]
	row := p.table[depth * p.width:][:p.width]
	next := p.table[(depth + 1) * p.width:][:p.width]
	base := bound - g.price
	for bin in p.bins {
		i := bin.start + bin.left
		base += row[i] - next[i]
	}
	Branch :: struct {
		id, bound, left: int,
	}
	order: [PB_PACK_WIDTH]Branch
	n := 0
	for id in g.items[:g.count] {
		item := &p.items[id]
		bin := p.bins[item.bin]
		// Every remaining group must consume at least its minimum
		// weight across the bins. Only the excess can use this slack.
		if item.weight > bin.left || item.weight - g.minimum > slack {continue}
		i := bin.start + bin.left
		b := base + item.loss * PB_PACK_SCALE + next[i] - next[i - item.weight]
		if pb_pack_cut(p, b) {continue}
		j := n
		// Break ties in favor of leaving more room in the chosen bin.
		left := bin.left - item.weight
		for j > 0 {
			prev := order[j - 1]
			if prev.bound < b || prev.bound == b && prev.left >= left {break}
			order[j] = prev
			j -= 1
		}
		order[j] = Branch{id, b, left}
		n += 1
	}
	t.search.decisions += 1
	t.search.deterministic_time += f64(len(p.bins) + g.count) * SEARCH_WORK_SECONDS
	for branch in order[:n] {
		if pb_pack_cut(p, branch.bound) {break}
		item := &p.items[branch.id]
		p.bits[branch.id] = !lit_is_neg(item.lit)
		p.bins[item.bin].left -= item.weight
		if !pb_pack_visit(
			p,
			depth + 1,
			branch.bound,
			slack - (item.weight - g.minimum),
		) {return false}
		p.bins[item.bin].left += item.weight
		p.bits[branch.id] = lit_is_neg(item.lit)
	}
	return true
}

@(private)
pb_pack :: proc(t: ^PB_Tree, hints: []Literal) -> (PB_Route, Result, int, []bool) {
	n := int(t.f.num_vars)
	if size_of(int) < 8 ||
	   n > PB_PACK_WIDTH * PB_PACK_GROUPS ||
	   len(t.f.linears) > 2 * PB_PACK_GROUPS + PB_PACK_WIDTH {
		return .Ordinary, .Unknown, 0, nil
	}
	p := PB_Packing {
		tree  = t,
		items = make([]PB_Item, n),
	}
	defer delete(p.items)
	defer delete(p.bins)
	defer delete(p.groups)
	if !pb_pack_shape(&p, t.f) || !pb_pack_costs(&p) {return .Ordinary, .Unknown, 0, nil}
	when PB_PROFILE {benchmark_pb_route = "choice-packing"}
	t.search.bound = t.sign * p.base
	if pb_interrupt(t) {return pb_finish(t, false)}
	p.bits = make([]bool, n)
	defer delete(p.bits)
	for l in hints {p.bits[lit_var(l)] = !lit_is_neg(l)}
	pb_offer(t, p.bits)
	if pb_interrupt(t) {return pb_finish(t, false)}
	if t.cost == p.base || p.slack < 0 {return pb_finish(t, true)}
	for item, j in p.items {p.bits[j] = lit_is_neg(item.lit)}
	if t.best == nil {
		pb_pack_start(&p)
		if pb_interrupt(t) {return pb_finish(t, false)}
		if t.cost == p.base {return pb_finish(t, true)}
		for item, j in p.items {p.bits[j] = lit_is_neg(item.lit)}
	}
	p.table = make([]int, (len(p.groups) + 1) * p.width)
	defer delete(p.table)
	pb_pack_price(&p)
	best := min(int)
	prices: [PB_PACK_GROUPS]int
	for pass in 0 ..< 32 {
		bound, ok := pb_pack_table(&p)
		if !ok || pb_interrupt(t) {return pb_finish(t, false)}
		if bound > best {
			best = bound
			for g, k in p.groups {prices[k] = g.price}
			lower := -int(lp_floor_div(-i128(bound), PB_PACK_SCALE))
			t.search.bound = t.sign * (p.base + max(0, lower))
			if pb_pack_cut(&p, bound) {return pb_finish(t, true)}
		}
		pb_pack_update(&p, pass)
	}
	for &g, k in p.groups {g.price = prices[k]}
	if _, ok := pb_pack_table(&p); !ok {return pb_finish(t, false)}
	pb_pack_order(&p)
	bound, ok := pb_pack_table(&p)
	complete := ok && pb_pack_visit(&p, 0, bound, p.slack)
	return pb_finish(t, complete)
}
