// Bounded preference repairs of an already feasible roster.
package scheduling

import "base:intrinsics"
import "core:math/rand"
import "core:slice"
import "core:time"
import screen "screen"

Shift :: struct {
	start, end, night, weekend: i32,
}
Limits :: struct {
	lo, hi, price: [4]i32,
}
Options :: struct {
	seed:                             u64,
	time_ns, repair_ns:               i64,
	rounds, per_worker, weekly, rest: i32,
}
Report :: struct {
	score,
	upper_bound,
	gain,
	rounds,
	screened,
	recovered,
	solves,
	proven,
	improvements,
	last_bound,
	stopped: i64,
}

Worker :: struct {
	work:             [dynamic]int,
	load:             [4]i32,
	week, count, end: int,
}

Roster :: struct {
	shifts:            []Shift,
	limits:            []Limits,
	points:            []i8,
	owners, reference: []i32,
	workers:           []Worker,
	opts:              Options,
}

load :: proc(s: Shift) -> [4]i32 {
	return {s.end - s.start, 1, s.night, s.weekend}
}

points :: proc(r: ^Roster, i, p: int) -> i32 {
	return i32(r.points[i * len(r.workers) + p])
}

// Reconstruct calendars from the complete assignment. This is also the
// independent check after a proposed change, outside the local model.
index_roster :: proc(r: ^Roster) -> (i64, bool) {
	for &w in r.workers {
		clear(&w.work)
		w.load = {}
		w.week, w.count, w.end = -1, 0, -int(r.opts.rest)
	}
	score: i64
	for id, i in r.owners {
		p := int(id)
		if p < 0 || p >= len(r.workers) || points(r, i, p) < 0 {return 0, false}
		s := r.shifts[i]
		w := &r.workers[p]
		if int(s.start) < w.end + int(r.opts.rest) {return 0, false}
		week := int(s.start) / 168
		if week != w.week {w.week, w.count = week, 0}
		w.count += 1
		if w.count > int(r.opts.weekly) {return 0, false}
		w.end = int(s.end)
		append(&w.work, i)
		w.load += load(s)
		score += i64(points(r, i, p))
	}
	for &w, p in r.workers {
		for v, k in w.load {
			if v < r.limits[p].lo[k] || v > r.limits[p].hi[k] {return 0, false}
		}
	}
	return score, true
}

Release :: struct {
	team:    [4]int,
	size, n: int,
	ids:     [32]int,
	jobs:    [32]screen.Job,
	slack:   [4][4][2]i32,
}

PRICE_SCALE :: 360360

// Arbitrary signed prices guide selection but never change feasibility.
adjusted :: proc(r: ^Roster, i, p: int) -> i128 {
	v := i128(points(r, i, p)) * PRICE_SCALE
	for a, k in load(r.shifts[i]) {v -= i128(a) * i128(r.limits[p].price[k])}
	return v
}

// Split preference into adjusted assignment points and workload charges.
// Maximize each independently and round down only after summing all terms.
upper_bound :: proc(r: ^Roster) -> i64 {
	total, plain := i128(0), i128(0)
	for &w in r.limits {
		for v, k in w.price {total += i128(v) * i128(w.hi[k] if v > 0 else w.lo[k])}
	}
	for _, i in r.shifts {
		best, raw := min(i128), i32(0)
		for p in 0 ..< len(r.workers) {
			v := points(r, i, p)
			if v < 0 {continue}
			best = max(best, adjusted(r, i, p))
			raw = max(raw, v)
		}
		total += best
		plain += i128(raw)
	}
	return i64(min(plain, total / PRICE_SCALE))
}

select_release :: proc(r: ^Roster, team, ids: []i32) -> (b: Release) {
	for p, q in team {b.team[q] = int(p)}
	b.size = len(team)
	if len(ids) > 0 {
		for id, i in ids {b.ids[i] = int(id)}
		b.n = len(ids)
		return
	}
	// Choose a poorly placed shift and a better eligible recipient.
	// A random teammate can supply a compensating trade.
	anchor := -1
	if b.size == 0 {
		best := i128(0)
		for _ in 0 ..< min(12, len(r.shifts)) {
			i := rand.int_max(len(r.shifts))
			p := int(r.owners[i])
			base := adjusted(r, i, p)
			for q in 0 ..< len(r.workers) {
				if p == q || points(r, i, q) < 0 {continue}
				gain := adjusted(r, i, q) - base
				if gain > best {
					best, anchor = gain, i
					b.team[0], b.team[1], b.size = p, q, 2
				}
			}
		}
		if b.size == 0 {b.team[0] = int(r.owners[rand.int_max(len(r.owners))]); b.size = 1}
		for b.size < min(4, len(r.workers)) {
			p := rand.int_max(len(r.workers))
			if !slice.contains(b.team[:b.size], p) {b.team[b.size] = p; b.size += 1}
		}
	}
	// Keep the highest ranked transfers and one random job per worker.
	for p in b.team[:b.size] {
		work := r.workers[p].work[:]
		take := min(len(work), int(r.opts.per_worker))
		if take == 0 {continue}
		picks: [8]int
		keys: [8]i128
		for i, j in work {
			gain := min(i128)
			for q in b.team[:b.size] {
				if p != q &&
				   points(r, i, q) >= 0 {gain = max(gain, adjusted(r, i, q) - adjusted(r, i, p))}
			}
			if i == anchor {gain = max(i128)}
			k := min(j, take - 1)
			for k > 0 && keys[k - 1] < gain {
				if k < take - 1 {keys[k], picks[k] = keys[k - 1], picks[k - 1]}
				k -= 1
			}
			if k < take - 1 {keys[k], picks[k] = gain, i}
		}
		last := rand.int_max(len(work) - (take - 1))
		for i in work {
			if slice.contains(picks[:take - 1], i) {continue}
			if last == 0 {picks[take - 1] = i; break}
			last -= 1
		}
		if take == 1 && anchor >= 0 && r.owners[anchor] == i32(p) {picks[0] = anchor}
		copy(b.ids[b.n:], picks[:take])
		b.n += take
	}
	slice.sort(b.ids[:b.n])
	return
}

// IDs and calendars are chronological. Remove the released assignments
// before testing rest, but count them in the incumbent workload and week.
prepare :: proc(r: ^Roster, b: ^Release) {
	jobs := b.jobs[:b.n]
	for &j, i in jobs {
		s := r.shifts[b.ids[i]]
		j.start, j.end, j.load = s.start, s.end, load(s)
	}
	for p, q in b.team[:b.size] {
		w := &r.workers[p]
		for x, k in w.load {b.slack[q][k] = {x - r.limits[p].lo[k], r.limits[p].hi[k] - x}}
		first, stop, next := 0, 0, 0
		for &j, i in jobs {
			id := b.ids[i]
			if int(r.owners[id]) == p {j.owner = i32(q)}
			week := j.start / 168
			for first < len(w.work) && r.shifts[w.work[first]].start / 168 < week {first += 1}
			stop = max(stop, first)
			for stop < len(w.work) && r.shifts[w.work[stop]].start / 168 == week {stop += 1}
			j.week_slack[q] = r.opts.weekly - i32(stop - first)
			for next < len(w.work) {
				k := w.work[next]
				if int(r.shifts[k].end) + int(r.opts.rest) > int(j.start) &&
				   !slice.contains(b.ids[:b.n], k) {break}
				next += 1
			}
			j.points[q] = points(r, id, p)
			if next < len(w.work) &&
			   int(r.shifts[w.work[next]].start) < int(j.end) + int(r.opts.rest) {j.points[q] = -1}
		}
	}
}

// Validate the full problem before selection. Invalid inputs never reach
// the fixed-size arrays in the native certificate or repair builder.
repair :: proc(r: ^Roster, team, ids: []i32, stop: ^bool) -> (report: Report, ok: bool) {
	begin := time.tick_now()
	o := r.opts
	if o.rounds < 1 ||
	   o.per_worker < 1 ||
	   o.per_worker > 8 ||
	   o.rest < 0 ||
	   o.weekly < 1 ||
	   o.time_ns < 0 ||
	   o.repair_ns <= 0 {return}
	if len(r.shifts) == 0 ||
	   len(r.limits) < 2 ||
	   len(r.owners) != len(r.shifts) ||
	   len(r.points) != len(r.shifts) * len(r.limits) ||
	   len(r.reference) != 0 && len(r.reference) != len(r.shifts) {return}
	if len(team) == 1 ||
	   len(team) > 4 ||
	   len(ids) > 32 ||
	   len(ids) > 0 && (len(team) == 0 || o.rounds != 1) {return}
	for p, q in team {if p < 0 || int(p) >= len(r.limits) || slice.contains(team[:q], p) {return}}
	for id, i in ids {
		if id < 0 ||
		   int(id) >= len(r.shifts) ||
		   i > 0 && id <= ids[i - 1] ||
		   !slice.contains(team, r.owners[id]) {return}
	}
	for s, i in r.shifts {
		if s.start < 0 ||
		   s.end <= s.start ||
		   i > 0 && s.start < r.shifts[i - 1].start ||
		   s.night < 0 ||
		   s.night > 1 ||
		   s.weekend < 0 ||
		   s.weekend > 1 {return}
	}
	for v in r.points {if v < -1 || v > 3 {return}}
	for p in r.reference {if p < 0 || int(p) >= len(r.limits) {return}}
	for &l in r.limits {for lo, k in l.lo {if lo < 0 || lo > l.hi[k] {return}}}
	r.workers = make([]Worker, len(r.limits))
	defer {
		for &w in r.workers {delete(w.work)}
		delete(r.workers)
	}
	score, valid := index_roster(r)
	if !valid {return}
	report.score = score
	report.upper_bound = upper_bound(r)
	state := rand.create(o.seed)
	context.random_generator = rand.default_random_generator(&state)
	for _ in 0 ..< o.rounds {
		limit := time.Duration(o.repair_ns)
		if o.time_ns > 0 {limit = min(limit, time.Duration(o.time_ns) - time.tick_since(begin))}
		if limit <= 0 || stop != nil && intrinsics.atomic_load(stop) {report.stopped = 1; break}
		b := select_release(r, team, ids)
		if !attempt(r, &b, &report, begin, stop) {return}
	}
	if stop != nil && intrinsics.atomic_load(stop) ||
	   o.time_ns > 0 && time.tick_since(begin) >= time.Duration(o.time_ns) {report.stopped = 1}
	if report.score > report.upper_bound {return}
	ok = true
	return
}
