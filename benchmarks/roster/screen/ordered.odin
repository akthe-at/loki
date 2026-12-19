// Sweep sorted work instead of testing every pair of owned and released shifts.
package screen

import "base:runtime"

Schedule :: struct {
	n:     i32,
	work:  [40]i32,
	slack: [4][2]i32,
}
#assert(size_of(Schedule) == 49 * size_of(i32))

@(export)
ed_ordered_screen :: proc "c" (
	slots: [^]Slot,
	points: [^]i8,
	people: i32,
	team: ^[4]i32,
	ids: [^]i32,
	n: i32,
	schedules: ^[4]Schedule,
	weekly, rest: i32,
	candidates: [^]Candidate,
) -> i32 {
	context = runtime.default_context()
	assert(0 <= n && n <= 32)
	jobs: [32]Job
	for id, i in ids[:n] {
		slot := slots[id]
		jobs[i].start, jobs[i].end, jobs[i].load = slot.start, slot.end, slot.load
		jobs[i].owner = -1
	}
	slack: [4][4][2]i32
	for &schedule, q in schedules^ {
		slack[q] = schedule.slack
		work := schedule.work[:schedule.n]
		// IDs increase in start time order. Remove every released job
		// from the fixed intervals but count it in incumbent weekly loads.
		fixed: [40]i32
		k, m := 0, 0
		for id in work {
			for k < int(n) && ids[k] < id {k += 1}
			if k < int(n) && ids[k] == id {
				jobs[k].owner = i32(q)
			} else {
				fixed[m] = id
				m += 1
			}
		}
		start, stop, next := 0, 0, 0
		for &j, i in jobs[:n] {
			week := j.start / 168
			for start < len(work) && slots[work[start]].start / 168 < week {start += 1}
			stop = max(start, stop)
			for stop < len(work) && slots[work[stop]].start / 168 == week {stop += 1}
			j.week_slack[q] = weekly - i32(stop - start)
			// The first remaining interval is the earliest possible
			// conflict. Later starts cannot overlap if this one is too late.
			for next < m && slots[fixed[next]].end + rest <= j.start {next += 1}
			if next < m && slots[fixed[next]].start < j.end + rest {
				j.points[q] = -1
			} else {
				j.points[q] = i32(points[ids[i] * people + team[q]])
			}
		}
	}
	for &j in jobs[:n] {assert(j.owner >= 0 && j.points[j.owner] >= 0)}
	return evaluate(
		raw_data(jobs[:]),
		n,
		4,
		raw_data(slack[:]),
		rest,
		1,
		candidates,
		ordered = true,
	)
}
