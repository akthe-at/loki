// Same shuffled stable ordering as pricing.Selector on the ED benchmark.
package screen

import "base:runtime"
import "core:math/bits"

// Python 3.13 Random._randbelow draws the high bit_length(n) bits and
// rejects out-of-range values, even when n is a power of two.
draw :: proc(words: []u32, pos: ^int, n: int) -> int {
	shift := bits.leading_zeros(u32(n))
	for pos^ < len(words) {
		v := int(words[pos^] >> shift)
		pos^ += 1
		if v < n {return v}
	}
	return -1
}

// Each physician's sorted jobs occupy one row, prefixed by its length.
// Costs are nonnegative for eligible recipients and -1 for exclusions.
// On buffer exhaustion the caller retries from the original stream position.
@(export)
ed_rank :: proc "c" (
	cost: [^]i32,
	people: i32,
	work: [^][41]i32,
	team: ^[4]i32,
	count, target: i32,
	words: [^]u32,
	start, available: i32,
	out: [^]i32,
) -> i32 {
	context = runtime.default_context()
	assert(1 <= count && count <= 8)
	pos, written := int(start), 0
	for owner in team^ {
		row := work[owner]
		n := int(row[0])
		jobs := row[1:1 + n]
		for i := n - 1; i > 0; i -= 1 {
			k := draw(words[:available], &pos, i + 1)
			if k < 0 {return -1}
			jobs[i], jobs[k] = jobs[k], jobs[i]
		}
		keys: [40]i32
		for id, i in jobs {
			base := id * people
			best := max(i32)
			for p in team^ {
				v := cost[base + p]
				if p != owner && v >= 0 {best = min(best, v)}
			}
			gain := min(i32)
			if best < max(i32) {gain = cost[base + owner] - best}
			k := i
			for k > 0 && keys[k - 1] < gain {
				keys[k], jobs[k] = keys[k - 1], jobs[k - 1]
				k -= 1
			}
			keys[k], jobs[k] = gain, id
		}
		if n > int(count) {
			k := draw(words[:available], &pos, n - int(count) + 1)
			if k < 0 {return -1}
			jobs[count - 1] = jobs[int(count) - 1 + k]
		}
		take := min(n, int(count))
		if owner == team[0] && target >= 0 {
			found := false
			for id in jobs[:take] {found ||= id == target}
			if !found {jobs[take - 1] = target}
		}
		copy(out[1 + written:1 + written + take], jobs[:take])
		written += take
	}
	out[0] = i32(written)
	return i32(pos)
}
