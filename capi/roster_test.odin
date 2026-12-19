package capi

import roster "../scheduling"
import "core:mem"
import "core:testing"

@(test)
roster_repair :: proc(t: ^testing.T) {
	tr: mem.Tracking_Allocator
	mem.tracking_allocator_init(&tr, context.allocator)
	capi_allocator = mem.tracking_allocator(&tr)
	defer {
		capi_allocator = {}
		testing.expect_value(t, len(tr.allocation_map), 0)
		testing.expect_value(t, len(tr.bad_free_array), 0)
		mem.tracking_allocator_destroy(&tr)
	}
	shifts := []roster.Shift{{0, 6, 0, 0}, {24, 30, 0, 0}, {48, 57, 0, 0}, {72, 84, 1, 0}}
	workers: [4]roster.Limits
	for &w in workers {w.hi = {12, 1, 1, 1}}
	points := []i8{0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1}
	owners := []i32{0, 1, 2, 3}
	reference := []i32{0, 1, 2, 3}
	opts := roster.Options {
		repair_ns  = 1000000000,
		rounds     = 1,
		per_worker = 8,
		weekly     = 1,
		rest       = 8,
	}
	report: roster.Report
	testing.expect_value(
		t,
		loki_roster_repair(
			raw_data(shifts),
			4,
			raw_data(workers[:]),
			4,
			raw_data(points),
			raw_data(owners),
			raw_data(reference),
			nil,
			0,
			nil,
			0,
			&opts,
			nil,
			&report,
		),
		OK,
	)
	testing.expect_value(t, report.score, 9)
	testing.expect_value(t, report.upper_bound, 9)
	testing.expect_value(t, report.gain, 6)
	testing.expect_value(t, report.proven, 1)
	testing.expect_value(t, owners[0], 1)
	testing.expect_value(t, owners[1], 0)
	// Invalid callers cannot change a previously returned roster or report.
	points[1] = -1
	testing.expect_value(
		t,
		loki_roster_repair(
			raw_data(shifts),
			4,
			raw_data(workers[:]),
			4,
			raw_data(points),
			raw_data(owners),
			nil,
			nil,
			0,
			nil,
			0,
			&opts,
			nil,
			&report,
		),
		ERR_ARGUMENT,
	)
	testing.expect_value(t, report.score, 9)
	testing.expect_value(t, owners[0], 1)
}
