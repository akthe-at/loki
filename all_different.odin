package loki

// add_all_different requires every variable to take a different value.
add_all_different :: proc(m: ^Model, vars: []Int_Var) {
	if len(vars) < 2 {
		return
	}

	unique := true
	seen := make(map[Int_Var]bool)
	defer delete(seen)
	for x in vars {
		if seen[x] {
			unique = false
			break
		}
		seen[x] = true
	}
	if unique {
		all_diff_add(m, vars)
	}

	groups := make(map[int][dynamic]Literal)
	defer {
		for _, group in groups {
			delete(group)
		}
		delete(groups)
	}
	for x in vars {

		runs := m.formula.int_domains[x]
		for run in runs {
			for value in run.lo ..= run.hi {
				literal := int_eq(m, x, value)
				group := groups[value]
				append(&group, literal)
				groups[value] = group
			}
		}

	}
	for _, group in groups {
		if len(group) >= 2 {
			add_at_most_one(m, group[:])
		}
	}
}
