package scheduling

import loki ".."
import "core:time"
import screen "screen"

// Evaluate an assignment in team coordinates without consulting the LP.
// Check every workload dimension, rest interval and week including fixed work.
check :: proc(b: ^Release, choice: [32]int, rest: int) -> (int, bool) {
	gain := 0
	change: [4][4]int
	weeks: [4]int
	for &j, i in b.jobs[:b.n] {
		p, old := choice[i], int(j.owner)
		if p < 0 || p >= b.size || j.points[p] < 0 {return 0, false}
		gain += int(j.points[p] - j.points[old])
		for v, k in j.load {change[p][k] += int(v); change[old][k] -= int(v)}
		weeks[p] += 1
		weeks[old] -= 1
		if i + 1 == b.n || j.start / 168 != b.jobs[i + 1].start / 168 {
			for q in 0 ..< b.size {if weeks[q] > int(j.week_slack[q]) {return 0, false}}
			weeks = {}
		}
		for h in i + 1 ..< b.n {
			if int(b.jobs[h].start) >= int(j.end) + rest {break}
			if choice[h] == p {return 0, false}
		}
	}
	for q in 0 ..< b.size {
		for v, k in change[q] {
			if v < -int(b.slack[q][k][0]) || v > int(b.slack[q][k][1]) {return 0, false}
		}
	}
	return gain, true
}

Choices :: [32][4]loki.Literal

// Express binary choices by complementary literals. Larger choices get
// exactly-one rows. A singleton is pinned and remains in all load sums.
build :: proc(m: ^loki.Model, r: ^Roster, b: ^Release, x: ^Choices) {
	jobs := b.jobs[:b.n]
	for &j, i in jobs {
		group: [4]loki.Literal
		count := 0
		for score in j.points[:b.size] {count += int(score >= 0)}
		if count == 2 {
			owner := loki.new_bool_var(m)
			for score, p in j.points[:b.size] {
				if score >= 0 {x[i][p] = owner if p == int(j.owner) else loki.lit_not(owner)}
			}
		} else {
			n := 0
			for score, p in j.points[:b.size] {
				if score < 0 {continue}
				x[i][p] = loki.new_bool_var(m)
				group[n] = x[i][p]
				n += 1
			}
			loki.add_linear(m, group[:n], nil, .Eq, 1)
		}
		loki.add_hint(m, x[i][j.owner], true)
	}
	for p in 0 ..< b.size {
		lits: [32]loki.Literal
		weights: [32]int
		for band, k in b.slack[p] {
			n, base := 0, 0
			for &j, i in jobs {
				if j.points[p] < 0 || j.load[k] == 0 {continue}
				if int(j.owner) == p {base += int(j.load[k])}
				lits[n], weights[n] = x[i][p], int(j.load[k])
				n += 1
			}
			loki.add_linear(m, lits[:n], weights[:n], .Ge, base - int(band[0]))
			loki.add_linear(m, lits[:n], weights[:n], .Le, base + int(band[1]))
		}
		n, base := 0, 0
		for &j, i in jobs {
			if j.points[p] >= 0 {
				lits[n] = x[i][p]
				n += 1
				if int(j.owner) == p {base += 1}
				for h in i + 1 ..< b.n {
					if int(jobs[h].start) >= int(j.end) + int(r.opts.rest) {break}
					if jobs[h].points[p] >= 0 {
						loki.add_clause(m, loki.lit_not(x[i][p]), loki.lit_not(x[h][p]))
					}
				}
			}
			if i + 1 == b.n || j.start / 168 != jobs[i + 1].start / 168 {
				cap := base + int(j.week_slack[p])
				if n > cap {loki.add_linear(m, lits[:n], nil, .Le, cap)}
				n, base = 0, 0
			}
		}
	}
}

// A point outweighs every possible secondary owner match combined.
solve :: proc(
	r: ^Roster,
	b: ^Release,
	begin: time.Tick,
	stop: ^bool,
) -> (
	choice: [32]int,
	proven: bool,
) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x: Choices
	build(&m, r, b, &x)
	durations(&m, b, &x)
	terms: [128]loki.Literal
	costs: [128]int
	n := 0
	for &j, i in b.jobs[:b.n] {
		choice[i] = int(j.owner)
		for score, p in j.points[:b.size] {
			if score < 0 {continue}
			value := int(score)
			if len(r.reference) > 0 {
				value = value * (b.n + 1) + int(int(r.reference[b.ids[i]]) == b.team[p])
			}
			terms[n], costs[n] = x[i][p], -value
			n += 1
		}
	}
	goal := loki.Goal {
		lits    = terms[:n],
		weights = costs[:n],
	}
	limit := time.Duration(r.opts.repair_ns)
	if r.opts.time_ns > 0 {
		limit = min(limit, time.Duration(r.opts.time_ns) - time.tick_since(begin))
		if limit <= 0 {return}
	}
	search := loki.Search {
		time_limit = limit,
		stop       = stop,
	}
	status, _, bits := loki.experimental_pb(&m, goal, &search)
	defer delete(bits)
	if status != .Sat {return}
	for &j, i in b.jobs[:b.n] {
		for score, p in j.points[:b.size] {
			if score >= 0 && loki.lit_is_true(x[i][p], bits) {choice[i] = p}
		}
	}
	proven = search.optimal
	return
}

attempt :: proc(r: ^Roster, b: ^Release, report: ^Report, begin: time.Tick, stop: ^bool) -> bool {
	prepare(r, b)
	suggestions: [3]screen.Candidate
	bound := screen.evaluate(
		raw_data(b.jobs[:]),
		i32(b.n),
		i32(b.size),
		raw_data(b.slack[:]),
		r.opts.rest,
		1,
		raw_data(suggestions[:]),
		ordered = true,
	)
	report.last_bound = i64(bound)
	report.rounds += 1
	if bound == 0 && len(r.reference) == 0 {
		report.screened += 1
		report.proven += 1
		return true
	}
	winner: [32]int
	best := 0
	if len(r.reference) == 0 {
		for &candidate in suggestions {
			choice: [32]int
			for &j, i in b.jobs[:b.n] {
				q := int(candidate.to[i]) - 1
				choice[i] = q if q >= 0 else int(j.owner)
			}
			if gain, ok := check(b, choice, int(r.opts.rest));
			   ok && gain > best {winner, best = choice, gain}
		}
	}
	if best == int(bound) && len(r.reference) == 0 {
		report.recovered += 1
		report.proven += 1
	} else {
		report.solves += 1
		choice, proven := solve(r, b, begin, stop)
		gain, ok := check(b, choice, int(r.opts.rest))
		if !ok || gain > int(bound) || proven && gain < best {return false}
		if proven {report.proven += 1; report.last_bound = i64(gain)}
		if gain >= best {winner, best = choice, gain}
	}
	if best > int(bound) {return false}
	if best == 0 {
		if len(r.reference) == 0 {return true}
		matches := 0
		for id, i in b.ids[:b.n] {
			matches +=
				int(int(r.reference[id]) == b.team[winner[i]]) -
				int(r.reference[id] == r.owners[id])
		}
		if matches <= 0 {return true}
	}
	for id, i in b.ids[:b.n] {r.owners[id] = i32(b.team[winner[i]])}
	score, valid := index_roster(r)
	if !valid || score != report.score + i64(best) {return false}
	report.score = score
	report.gain += i64(best)
	report.improvements += i64(best > 0)
	return true
}
