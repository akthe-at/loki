package loki

// add_mixed_linear adds "the weights of the true lits plus the sum of
// coefs[i] * vars[i] (op) k": a linear constraint over Boolean and integer
// variables together, such as "count = the number of nights a doctor works".
// weights and coefs may be nil, meaning 1 each. It binds while every
// enforcement literal is true, and inside a rule only while the rule is in
// force. It panics if a number doesn't fit (see SUM_LIMIT).
add_mixed_linear :: proc(
	m: ^Model,
	lits: []Literal,
	weights: []int,
	vars: []Int_Var,
	coefs: []int,
	op: Linear_Op,
	k: int,
	enforcement: []Literal = nil,
) {
	// Step 1: the two asserts (one weight per literal, one coef per variable),
	// then the size check with int_sum_fits (panic like add_int_linear does),
	// then hand everything to add_int_sum.
	assert(
		weights == nil || len(weights) == len(lits),
		"loki: add_mixed_linear: one weight per literal",
	)
	assert(
		coefs == nil || len(coefs) == len(vars),
		"loki: add_mixed_linear: one coef per variable",
	)
	if !int_sum_fits(m, lits, weights, vars, coefs, k) {
		panic("loki: add_mixed_linear: numbers too large: see SUM_LIMIT")
	}
	add_int_sum(m, lits, weights, vars, coefs, op, k, enforcement)
}

// add_max_equality adds "target = the largest of vars". Inside a rule it
// binds only while the rule is in force. It panics if vars is empty, or if a
// difference target - vars[i] doesn't fit (see SUM_LIMIT).
add_max_equality :: proc(m: ^Model, target: Int_Var, vars: []Int_Var) {
	if len(vars) == 0 {
		panic("loki: add_max_equality: no variables")
	}
	if !differences_fit(m, target, vars) {
		panic("loki: add_max_equality: numbers too large: see SUM_LIMIT")
	}
	add_extreme_equality(m, target, vars, 1)
}

// add_min_equality adds "target = the smallest of vars", like
// add_max_equality.
add_min_equality :: proc(m: ^Model, target: Int_Var, vars: []Int_Var) {
	if len(vars) == 0 {
		panic("loki: add_min_equality: no variables")
	}
	if !differences_fit(m, target, vars) {
		panic("loki: add_min_equality: numbers too large: see SUM_LIMIT")
	}
	add_extreme_equality(m, target, vars, -1)
}

// differences_fit reports whether target - x fits for every x of vars (see
// int_sum_fits). x - target is the same check: negating both coefficients
// changes no size.
differences_fit :: proc(m: ^Model, target: Int_Var, vars: []Int_Var) -> bool {
	for x in vars {
		if !int_linear_fits(m, {target, x}, {1, -1}, 0) {
			return false
		}
	}
	return true
}

// add_extreme_equality is add_max_equality for sign 1 and add_min_equality
// for sign -1. min is max with every number negated, so one proc, with
// "sign * (target - x) >= 0" in place of "target >= x", does both:
//
//	1. target is past every x (above for max, below for min):
//	   sign * (target - x) >= 0
//	2. target equals one of them: a new literal chosen[i] per x, with
//	   chosen[i] -> target <= x (for max), and at least one chosen[i] true
@(private)
add_extreme_equality :: proc(m: ^Model, target: Int_Var, vars: []Int_Var, sign: int) {
	coefs := [2]int{sign, -sign}
	for x in vars {
		add_int_linear(m, {target, x}, coefs[:], .Ge, 0)
	}

	when LOKI_NATIVE_LIN_MAX {
		inputs: [dynamic]Max_View
		defer delete(inputs)
		for x in vars {
			append(&inputs, Max_View{x, sign})
		}
		max_add(m, Max_View{target, sign}, inputs[:])
	} else {
		chosen := make([]Literal, len(vars))
		defer delete(chosen)

		for x, i in vars {
			chosen[i] = new_bool_var(m)
			add_int_linear(m, {target, x}, coefs[:], .Le, 0, chosen[i:i + 1])
		}

		add_clause(m, ..chosen)
	}
}

// add_abs_equality adds "target = |x|". Inside a rule it binds only while
// the rule is in force. It panics if target + x or target - x doesn't fit
// (see SUM_LIMIT).
//
// It is max(x, -x), with x's own sign as the choice: [x >= 0] picks x,
// ¬[x >= 0] picks -x. So no new literal is needed, and fixing target to 3
// leaves x two values, -3 and 3.
add_abs_equality :: proc(m: ^Model, target: Int_Var, x: Int_Var) {
	if !abs_equality_fits(m, target, x) {
		panic("loki: add_abs_equality: numbers too large: see SUM_LIMIT")
	}
	plus := [2]int{1, -1} // target - x
	minus := [2]int{1, 1} // target + x
	add_int_linear(m, {target, x}, plus[:], .Ge, 0)
	add_int_linear(m, {target, x}, minus[:], .Ge, 0)

	when LOKI_NATIVE_LIN_MAX {
		max_add(m, Max_View{target, 1}, {Max_View{x, 1}, Max_View{x, -1}})
	} else {
		nonneg := int_ge(m, x, 0)
		add_int_linear(m, {target, x}, plus[:], .Le, 0, {nonneg})
		add_int_linear(m, {target, x}, minus[:], .Le, 0, {lit_not(nonneg)})
	}
}

// abs_equality_fits reports whether both target - x and target + x fit.
abs_equality_fits :: proc(m: ^Model, target, x: Int_Var) -> bool {
	return(
		int_linear_fits(m, {target, x}, {1, -1}, 0) &&
		int_linear_fits(m, {target, x}, {1, 1}, 0) \
	)
}
