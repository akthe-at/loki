// Integer upper bounds for roster repairs. A release has at most 32 shifts and 4 doctors.
// Each column moves one shift from its incumbent to an alternative. Keeping
// every shift is feasible, so all rows A*x <= b start with nonnegative slack.
package roster_screen

import "core:math"

Job :: struct {
	start, end, owner: i32,
	load:              [4]i32,
	points:            [4]i32, // -1 excludes unavailable or fixed-conflicting work
	week_slack:        [4]i32,
}

Transfer :: struct {
	job, from, to, gain: int,
}

#assert(size_of(Job) == 15 * size_of(i32))

MAX_ROWS :: 128
MAX_MOVES :: 96
Row :: struct {
	a: [MAX_MOVES]int,
	b: int,
}
Problem :: struct {
	rows:  [MAX_ROWS]Row,
	moves: [MAX_MOVES]Transfer,
	m, n:  int,
}

// Dropping a redundant row or running out of space only relaxes the bound.
add :: proc(p: ^Problem, row: Row) {
	if p.m == MAX_ROWS {return}
	assert(row.b >= 0)
	possible := 0
	for k in 0 ..< p.n {possible += max(row.a[k], 0)}
	if possible > row.b {
		p.rows[p.m] = row
		p.m += 1
	}
}

change :: proc(move: Transfer, doctor: int) -> int {
	return int(move.to == doctor) - int(move.from == doctor)
}

calendar :: proc(p: ^Problem, jobs: []Job, doctor, rest: int) {
	for &j, i in jobs {
		week := j.start / 168
		if i == 0 || jobs[i - 1].start / 168 != week {
			row := Row {
				b = int(j.week_slack[doctor]),
			}
			for move, k in p.moves[:p.n] {
				if jobs[move.job].start / 168 == week {
					row.a[k] = change(move, doctor)
				}
			}
			add(p, row)
		}
		if j.points[doctor] < 0 {continue}
		for h in i + 1 ..< len(jobs) {
			if int(jobs[h].start) >= int(j.end) + rest {break}
			if jobs[h].points[doctor] < 0 {continue}
			// At most one end of a conflicting pair can belong to this doctor.
			row := Row {
				b = 1 - int(j.owner == i32(doctor)) - int(jobs[h].owner == i32(doctor)),
			}
			for move, k in p.moves[:p.n] {
				if move.job == i || move.job == h {row.a[k] = change(move, doctor)}
			}
			add(p, row)
		}
	}
}

// A bounded number of dictionary pivots suggests nonnegative row prices.
// The dictionary holds the gain row and m basic variables as functions
// of n nonbasic variables. A slack's negative reduced cost is its price.
// No floating-point value or termination status can authorize a skip.
prices :: proc(p: ^Problem, split: ^int = nil, candidate: ^Candidate = nil) -> (y: [MAX_ROWS]int) {
	d: [MAX_ROWS + 1][MAX_MOVES + 1]f64
	basic: [MAX_ROWS]int
	free: [MAX_MOVES]int
	for move, k in p.moves[:p.n] {
		free[k] = k
		d[p.m][k] = -f64(move.gain)
	}
	for &row, i in p.rows[:p.m] {
		basic[i] = p.n + i
		for a, k in row.a[:p.n] {d[i][k] = f64(a)}
		d[i][p.n] = f64(row.b)
	}
	for step in 0 ..< 100 {
		col := -1
		best := -1e-8
		for cost, k in d[p.m][:p.n] {
			if cost < best {best, col = cost, k}
		}
		if col < 0 {break}
		r := -1
		ratio := f64(1e30)
		for i in 0 ..< p.m {
			if d[i][col] <= 1e-8 {continue}
			t := d[i][p.n] / d[i][col]
			if t < ratio {ratio, r = t, i}
		}
		if r < 0 {break}
		free[col], basic[r] = basic[r], free[col]
		scale := 1 / d[r][col]
		d[r][col] = 1
		for &v in d[r][:p.n + 1] {v *= scale}
		for i in 0 ..= p.m {
			if i == r || d[i][col] == 0 {continue}
			a := d[i][col]
			d[i][col] = 0
			for k in 0 ..= p.n {d[i][k] -= a * d[r][k]}
		}
	}
	if candidate != nil {
		// Suggestions only. Recheck feasibility and original gain outside this LP.
		candidate^ = {}
		for id, i in basic[:p.m] {
			if id >= p.n {continue}
			x := d[i][p.n]
			if min(math.abs(x), math.abs(1 - x)) > 1e-6 {candidate.rounded = 1}
			if x > 0.5 {
				move := p.moves[id]
				candidate.to[move.job] = u8(move.to + 1)
			}
		}
	}
	if split != nil {
		best := 0.000001
		for id, i in basic[:p.m] {
			x := d[i][p.n]
			if id < p.n && min(x, 1 - x) > best {
				split^ = id
				best = min(x, 1 - x)
			}
		}
	}
	for id, k in free[:p.n] {
		v := d[p.m][k]
		if id >= p.n && v > 0 && v < 1e4 {
			y[id - p.n] = int(math.round(v * SCALE))
		}
	}
	return
}

// Each byte is zero to keep the original owner, or the team index plus one.
Candidate :: struct {
	to:      [32]u8,
	rounded: u8,
}
#assert(size_of(Candidate) == 33)

SCALE :: 65536
MAX_GAIN :: 3 * 32

// For any y >= 0, SCALE * gain <= b'y + (SCALE*g - A'y)'x.
// At most one transfer per shift is chosen. Maximize the residual separately
// for each shift, including staying put. With i32 inputs and capped prices,
// even 128 rows times 97 terms times 2^32 times 10^4 * SCALE fits i128.
certify :: proc(p: ^Problem, y: [MAX_ROWS]int) -> int {
	residual: [MAX_MOVES]i128
	for move, k in p.moves[:p.n] {residual[k] = i128(move.gain) * SCALE}
	total: i128
	for &row, i in p.rows[:p.m] {
		if y[i] == 0 {continue}
		total += i128(y[i]) * i128(row.b)
		for a, k in row.a[:p.n] {residual[k] -= i128(y[i]) * i128(a)}
	}
	best: [32]i128
	for move, k in p.moves[:p.n] {
		best[move.job] = max(best[move.job], residual[k])
	}
	for v in best {total += v}
	// At most one bonus can be earned, in addition to the ED point cap.
	return int(min(total / SCALE, 2 * MAX_GAIN))
}

evaluate :: proc(
	data: [^]Job,
	n, size: i32,
	slack: [^][4][2]i32,
	rest, refine: i32,
	candidates: [^]Candidate,
	ordered: bool = false,
) -> i32 {
	assert(0 <= n && n <= 32 && 2 <= size && size <= 4)
	jobs := data[:n]
	p: Problem
	offsets: [33]int
	for &j, i in jobs {
		if ordered {offsets[i] = p.n}
		row := Row {
			b = 1,
		}
		for score, q in j.points[:size] {
			assert(-1 <= score && score <= 3)
			if score < 0 || q == int(j.owner) {continue}
			row.a[p.n] = 1
			p.moves[p.n] = {i, int(j.owner), q, int(score) - int(j.points[j.owner])}
			p.n += 1
		}
		add(&p, row)
	}
	if ordered {offsets[n] = p.n}
	for q in 0 ..< int(size) {
		for band, dim in slack[q] {
			lower, upper: Row
			lower.b, upper.b = int(band[0]), int(band[1])
			for move, k in p.moves[:p.n] {
				delta := change(move, q) * int(jobs[move.job].load[dim])
				lower.a[k], upper.a[k] = -delta, delta
			}
			add(&p, lower)
			add(&p, upper)
		}
		if ordered {
			ordered_calendar(&p, jobs, q, int(rest), &offsets)
		} else if rest >= 0 {
			calendar(&p, jobs, q, int(rest))
		}
	}
	split := -1
	if refine == 0 {return i32(min(certify(&p, prices(&p)), MAX_GAIN))}
	root, left, right: ^Candidate
	if candidates != nil {
		root, left, right = &candidates[0], &candidates[1], &candidates[2]
		left^, right^ = {}, {}
	}
	bound := certify(&p, prices(&p, &split, root))
	// For binary transfer x, certify gain - M*x and gain + M*x.
	// The first bounds gain when x=0, the second minus M when x=1.
	// A fractional dictionary entry only suggests which transfer to price.
	if bound > 0 && split >= 0 {
		gain := p.moves[split].gain
		p.moves[split].gain -= MAX_GAIN
		without := certify(&p, prices(&p, nil, left))
		p.moves[split].gain = gain + MAX_GAIN
		with_move := certify(&p, prices(&p, nil, right)) - MAX_GAIN
		bound = min(bound, max(without, with_move))
	}
	return i32(min(bound, MAX_GAIN))
}

// Move columns are contiguous by job. Build the same calendar rows in the
// same order, touching only the columns in a week or a conflicting pair.
ordered_calendar :: proc(p: ^Problem, jobs: []Job, doctor, rest: int, offsets: ^[33]int) {
	for &j, i in jobs {
		week := j.start / 168
		if i == 0 || jobs[i - 1].start / 168 != week {
			stop := i + 1
			for stop < len(jobs) && jobs[stop].start / 168 == week {stop += 1}
			interval_row(p, doctor, int(j.week_slack[doctor]), offsets[i], offsets[stop])
		}
		if j.points[doctor] < 0 {continue}
		for h in i + 1 ..< len(jobs) {
			if int(jobs[h].start) >= int(j.end) + rest {break}
			if jobs[h].points[doctor] < 0 {continue}
			slack := 1 - int(j.owner == i32(doctor)) - int(jobs[h].owner == i32(doctor))
			interval_row(p, doctor, slack, offsets[i], offsets[i + 1], offsets[h], offsets[h + 1])
		}
	}
}

interval_row :: proc(p: ^Problem, doctor, slack, a, b: int, c := 0, d := 0) {
	// Only transfers to this physician have positive coefficients.
	possible := 0
	for k in a ..< b {possible += int(p.moves[k].to == doctor)}
	for k in c ..< d {possible += int(p.moves[k].to == doctor)}
	if possible <= slack || p.m == MAX_ROWS {return}
	row := &p.rows[p.m]
	row.b = slack
	for k in a ..< b {row.a[k] = change(p.moves[k], doctor)}
	for k in c ..< d {row.a[k] = change(p.moves[k], doctor)}
	p.m += 1
}
