// Rebuild dynamic constraints from the team's current work at each release.
// Only the slot data and eligible preference scores are static.
package screen

import "base:runtime"

Slot :: struct {
	start, end: i32,
	load:       [4]i32,
}

@(export)
ed_indexed_screen :: proc "c" (
	slots: [^]Slot,
	points: [^]i8,
	people: i32,
	team: [^]i32,
	size: i32,
	ids: [^]i32,
	n: i32,
	work: [^]i32,
	slack: [^][4][2]i32,
	weekly, rest, refine: i32,
	candidates: [^]Candidate,
) -> i32 {
	context = runtime.default_context()
	assert(0 <= n && n <= 32 && 2 <= size && size <= 4)
	jobs: [32]Job
	for id, i in ids[:n] {
		slot := slots[id]
		j := &jobs[i]
		j.start, j.end, j.load = slot.start, slot.end, slot.load
		j.owner = -1
		for p, q in team[:size] {
			j.points[q] = i32(points[id * people + p])
			j.week_slack[q] = weekly
		}
	}
	cursor := 0
	for q in 0 ..< size {
		count := int(work[cursor])
		cursor += 1
		for id in work[cursor:cursor + count] {
			slot := slots[id]
			fixed := true
			for other, i in ids[:n] {
				if id == other {
					jobs[i].owner = q
					fixed = false
					break
				}
			}
			for &j in jobs[:n] {
				if slot.start / 168 == j.start / 168 {j.week_slack[q] -= 1}
				if fixed && slot.start < j.end + rest && j.start < slot.end + rest {
					j.points[q] = -1
				}
			}
		}
		cursor += count
	}
	for &j in jobs[:n] {assert(j.owner >= 0 && j.points[j.owner] >= 0)}
	return evaluate(raw_data(jobs[:]), n, size, slack, rest, refine, candidates)
}
