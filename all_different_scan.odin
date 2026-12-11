package loki

@(private)
All_Diff_Step_Kind :: enum {
	None,
	Conflict,
	Raise_Lower,
	Lower_Upper,
}

@(private)
All_Diff_Step :: struct {
	kind:  All_Diff_Step_Kind,
	hall:  Interval,
	input: int,
}

// bounds contains one valid inclusive interval per input, in input order.
@(private)
all_diff_scan :: proc(bounds: []Interval, work: ^int = nil) -> All_Diff_Step {
	for left in bounds {
		for right in bounds {
			if work != nil {
				work^ += 1
			}
			lo, hi := left.lo, right.hi
			if lo > hi {
				continue
			}

			if work != nil {
				work^ += len(bounds)
			}
			counter: int
			for input in bounds {
				if input.lo >= lo && input.hi <= hi {
					counter += 1
				}
			}
			capacity := hi - lo + 1
			if counter > capacity {
				return All_Diff_Step{kind = .Conflict, hall = Interval{lo, hi}}
			}
			if counter < capacity {
				continue
			}
			if work != nil {
				work^ += len(bounds)
			}
			for input, i in bounds {
				if lo <= input.lo && input.lo <= hi && input.hi > hi {
					return All_Diff_Step{kind = .Raise_Lower, hall = {lo, hi}, input = i}
				}

				if input.lo < lo && lo <= input.hi && input.hi <= hi {
					return All_Diff_Step{kind = .Lower_Upper, hall = Interval{lo, hi}, input = i}
				}
			}
		}
	}
	return {}
}
