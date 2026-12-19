package capi

import roster "../scheduling"

// All pointers are borrowed for this call. The C caller's assignment is
// updated only after every accepted change passes a full roster check.
@(export)
loki_roster_repair :: proc "c" (
	shifts: [^]roster.Shift,
	n: i32,
	limits: [^]roster.Limits,
	people: i32,
	points: [^]i8,
	owners, reference: [^]i32,
	team: [^]i32,
	size: i32,
	released: [^]i32,
	count: i32,
	opts: ^roster.Options,
	stop: ^Stop,
	report: ^roster.Report,
) -> i32 {
	context = capi_context()
	if n < 1 || people < 2 || size < 0 || size > 4 || count < 0 || count > 32 {return ERR_COUNT}
	if shifts == nil ||
	   limits == nil ||
	   points == nil ||
	   owners == nil ||
	   opts == nil ||
	   report == nil ||
	   size > 0 && team == nil ||
	   count > 0 && released == nil {return ERR_NULL}
	r := roster.Roster {
		shifts = shifts[:n],
		limits = limits[:people],
		points = points[:int(n) * int(people)],
		owners = make([]i32, n),
		opts   = opts^,
	}
	defer delete(r.owners)
	copy(r.owners, owners[:n])
	if reference != nil {r.reference = reference[:n]}
	flag: ^bool
	if stop != nil {flag = &stop.requested}
	stats, ok := roster.repair(&r, team[:size], released[:count], flag)
	if !ok {return ERR_ARGUMENT}
	copy(owners[:n], r.owners)
	report^ = stats
	return OK
}
