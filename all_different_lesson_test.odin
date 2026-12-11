package loki

import "core:testing"

@(test)
all_different_hall_lower :: proc(t: ^testing.T) {
	result := all_diff_scan({{1, 2}, {1, 2}, {1, 3}})
	testing.expect_value(t, result.kind, All_Diff_Step_Kind.Raise_Lower)
	testing.expect_value(t, result.input, 2)
	testing.expect_value(t, result.hall, Interval{1, 2})
}

@(test)
all_different_hall_upper :: proc(t: ^testing.T) {
	result := all_diff_scan({{2, 3}, {2, 3}, {1, 3}})
	testing.expect_value(t, result.kind, All_Diff_Step_Kind.Lower_Upper)
	testing.expect_value(t, result.input, 2)
	testing.expect_value(t, result.hall, Interval{2, 3})
}

@(test)
all_different_hall_conflict :: proc(t: ^testing.T) {
	result := all_diff_scan({{1, 2}, {1, 2}, {1, 2}})
	testing.expect_value(t, result.kind, All_Diff_Step_Kind.Conflict)
	testing.expect_value(t, result.hall, Interval{1, 2})
}

@(test)
all_different_hall_no_bound_change :: proc(t: ^testing.T) {
	result := all_diff_scan({{1, 2}, {1, 2}, {0, 3}})
	testing.expect_value(t, result.kind, All_Diff_Step_Kind.None)
}

@(test)
all_different_hall_wide_domain :: proc(t: ^testing.T) {
	result := all_diff_scan({{-1, 0}, {-1, 0}, {-1, SUM_LIMIT}})
	testing.expect_value(t, result.kind, All_Diff_Step_Kind.Raise_Lower)
	testing.expect_value(t, result.input, 2)
	testing.expect_value(t, result.hall, Interval{-1, 0})
}
