package loki

// Give the weighted final objective a bounded run of LP-guided branching
// before starting its usual main-search and neighborhood rotation.
search_branch_profile :: proc(search: ^Search, goal_count: int) {
	search_partition_profile(search, goal_count)
	if goal_count > 1 {search.lp_branch_budget = 1.2}
}

// Split the most fractional Boolean and reoptimize after propagation.
// When all Booleans are integral, try the positive columns before the
// heap can decide unrelated bound literals. This is only a decision order.
// The normal propagators and integer search must still accept the point.
@(private)
lp_branch_pick :: proc(s: ^Solver) -> (Var, bool) {
	if s.lp_branch_next < 0 {
		best := LP_TOL
		chosen: Var
		for c, i in s.lp_cols {
			if i % PROPAGATE_CHECK == 0 && limit_reached(s) {return 0, false}
			s.search_work += 1
			if c.x >= 0 || s.values[c.v] != .Undef {continue}
			x := s.lp.x[i]
			if d := min(x, 1 - x); d > best {best, chosen = d, c.v}
		}
		if best > LP_TOL {
			s.lp_refresh = true
			return chosen, true
		}
		s.lp_branch_next = 0
	}
	for s.lp_branch_next < len(s.lp_cols) {
		i := s.lp_branch_next
		if i % PROPAGATE_CHECK == 0 && limit_reached(s) {return 0, false}
		s.lp_branch_next += 1
		s.search_work += 1
		c := s.lp_cols[i]
		if c.x < 0 && s.values[c.v] == .Undef && s.lp.x[i] > 0.5 {return c.v, true}
	}
	return 0, false
}
