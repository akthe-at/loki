package loki

import "core:slice"

// Int_Var is an integer variable of a Model, made by new_int_var or
// new_int_var_from_values.
//
// An integer variable costs no Boolean variables and no clauses. Its bound
// literals [x >= v] are made when something asks for one: int_ge, int_le and
// int_eq in the model, and the solver itself while it searches. So a domain
// of a billion values costs as little as one of two.
Int_Var :: distinct u32

// Int_Info is the model's side of an integer variable: the bound literals
// made for it so far, by value, and the literals int_eq made for it.
@(private)
Int_Info :: struct {
	lits: [dynamic]Value_Lit, // [x >= value]
	eqs:  [dynamic]Value_Lit, // [x == value]
}

// add_clause_always adds a clause that holds even inside a rule: the meaning
// of a literal loki made (the always-true literal, int_eq's) isn't part of a
// rule.
@(private)
add_clause_always :: proc(m: ^Model, lits: ..Literal) {
	in_rule := m.in_rule
	m.in_rule = false
	add_clause(m, ..lits)
	m.in_rule = in_rule
}

// model_true returns a literal that is true in every solution.
@(private)
model_true :: proc(m: ^Model) -> Literal {
	if l, ok := m.true_lit.?; ok {
		return l
	}
	l := new_bool_var(m)
	add_clause_always(m, l)
	m.true_lit = l
	return l
}

// int_var_make stores an integer variable over domain (sorted intervals with
// gaps between them, owned by m from now on).
@(private)
int_var_make :: proc(m: ^Model, domain: []Interval) -> Int_Var {
	append(&m.formula.int_domains, domain)
	append(&m.ints, Int_Info{})
	return Int_Var(len(m.ints) - 1)
}

// new_int_var creates an integer variable that takes one value from lo to hi.
// It panics if lo > hi, or if lo or hi is outside -SUM_LIMIT..SUM_LIMIT.
new_int_var :: proc(m: ^Model, lo, hi: int) -> Int_Var {
	if lo > hi {
		panic("loki: new_int_var: empty domain")
	}
	if lo < -SUM_LIMIT || hi > SUM_LIMIT {
		panic("loki: new_int_var: value too large: see SUM_LIMIT")
	}
	domain := make([]Interval, 1, clause_allocator(&m.formula))
	domain[0] = {lo, hi}
	return int_var_make(m, domain)
}

// new_int_var_from_values creates an integer variable that takes one of
// values, which may be in any order and repeat. Gaps between them are holes:
// {0, 2, 3, 4, 5, 9} can't be 1 or 6..8. It panics like new_int_var, and if
// values is empty.
new_int_var_from_values :: proc(m: ^Model, values: []int) -> Int_Var {
	if len(values) == 0 {
		panic("loki: new_int_var: empty domain")
	}
	for v in values {
		if v < -SUM_LIMIT || v > SUM_LIMIT {
			panic("loki: new_int_var: value too large: see SUM_LIMIT")
		}
	}

	sorted := slice.clone(values)
	defer delete(sorted)
	slice.sort(sorted)

	// one interval per run of consecutive values
	runs := 1
	for i in 1 ..< len(sorted) {
		if sorted[i] > sorted[i - 1] + 1 {
			runs += 1
		}
	}
	domain := make([]Interval, runs, clause_allocator(&m.formula))
	j := 0
	domain[0] = {sorted[0], sorted[0]}
	for v in sorted[1:] {
		if v > domain[j].hi + 1 {
			j += 1
			domain[j] = {v, v}
		} else {
			domain[j].hi = max(domain[j].hi, v)
		}
	}
	return int_var_make(m, domain)
}

// int_ge returns the literal [x >= v]. Below x's smallest value it is always
// true, above its largest always false, and in a hole it is the same literal
// as for the next value up. The first call for a value makes its literal.
int_ge :: proc(m: ^Model, x: Int_Var, v: int) -> Literal {
	d := m.formula.int_domains[x]
	if v <= dom_min(d) {
		return model_true(m)
	}
	value, ok := dom_next_ge(d, v)
	if !ok {
		return lit_not(model_true(m))
	}
	lits := &m.ints[x].lits
	i, found := enc_find(lits[:], value)
	if found {
		return lits[i].lit
	}
	l := new_bool_var(m)
	inject_at(lits, i, Value_Lit{value = value, lit = l})
	append(&m.formula.int_lits, Int_Lit{x = x, value = value, lit = l})
	return l
}

// int_le returns the literal [x <= v], which is ¬[x >= v+1].
int_le :: proc(m: ^Model, x: Int_Var, v: int) -> Literal {
	if v >= dom_max(m.formula.int_domains[x]) {
		return model_true(m) // also keeps v + 1 from overflowing
	}
	return lit_not(int_ge(m, x, v + 1))
}

// int_eq returns a literal that is true exactly when x == v. Each call makes a
// new literal (and three clauses), except for a v x can't take: then it's the
// always-false literal.
int_eq :: proc(m: ^Model, x: Int_Var, v: int) -> Literal {
	if at, ok := dom_next_ge(m.formula.int_domains[x], v); !ok || at != v {
		return lit_not(model_true(m))
	}
	ge := int_ge(m, x, v)
	le := int_le(m, x, v)
	e := new_bool_var(m)

	// e <-> ge and le:
	add_clause_always(m, lit_not(e), ge)
	add_clause_always(m, lit_not(e), le)
	add_clause_always(m, e, lit_not(ge), lit_not(le))
	append(&m.ints[x].eqs, Value_Lit{value = v, lit = e})

	return e
}

// int_value reads x's value from a solution of m: the largest value whose
// bound literal is true. The solve procs make sure a solution has the bound
// literals around each integer's value.
int_value :: proc(m: ^Model, x: Int_Var, solution: []bool) -> int {
	value := dom_min(m.formula.int_domains[x])
	for vl in m.ints[x].lits {
		if int(lit_var(vl.lit)) < len(solution) && lit_is_true(vl.lit, solution) {
			value = max(value, vl.value)
		}
	}
	return value
}

// int_sum_fits reports whether "the weights of the true lits plus the sum of
// coefs[i] * vars[i], compared with k" is safe for the solver's arithmetic:
// the weights and each term's spread (abs(coef) times its largest minus
// smallest value) plus abs(k - constant) add up to at most SUM_LIMIT, and the
// constant part (each coef times its smallest value) stays within SUM_LIMIT
// at every step. Then every sum the propagator works out stays within
// max(int). It works in i128, which holds any product of two ints, and
// allocates nothing. weights and coefs may be nil, meaning 1 each.
@(private)
int_sum_fits :: proc(
	m: ^Model,
	lits: []Literal,
	weights: []int,
	vars: []Int_Var,
	coefs: []int,
	k: int,
) -> bool {
	limit := i128(SUM_LIMIT) // SUM_LIMIT is an int: Odin won't compare it with an i128
	constant, spread: i128
	for i in 0 ..< len(lits) {
		spread += abs(i128(weights[i] if weights != nil else 1))
	}
	for x, i in vars {
		a := i128(coefs[i] if coefs != nil else 1)
		d := m.formula.int_domains[x]
		lo, hi := i128(dom_min(d)), i128(dom_max(d))
		constant += a * lo
		spread += abs(a) * (hi - lo)
		if abs(constant) > limit {
			return false
		}
	}
	return spread + abs(i128(k) - constant) <= limit
}

// int_linear_fits is int_sum_fits for add_int_linear's integer terms.
@(private)
int_linear_fits :: proc(m: ^Model, vars: []Int_Var, coefs: []int, k: int) -> bool {
	return int_sum_fits(m, nil, nil, vars, coefs, k)
}

// add_int_linear adds "sum of coefs[i] * vars[i] (op) k". coefs may be nil,
// meaning 1 each; a variable may appear more than once. It binds while every
// enforcement literal is true, and inside a rule only while the rule is in
// force, like add_linear. The solver propagates it on the variables' bounds,
// without a literal per value. It panics if a number doesn't fit (see
// SUM_LIMIT).
add_int_linear :: proc(
	m: ^Model,
	vars: []Int_Var,
	coefs: []int,
	op: Linear_Op,
	k: int,
	enforcement: []Literal = nil,
) {
	assert(coefs == nil || len(coefs) == len(vars), "loki: add_int_linear: one coef per variable")
	if !int_linear_fits(m, vars, coefs, k) {
		panic("loki: add_int_linear: numbers too large: see SUM_LIMIT")
	}
	add_int_sum(m, nil, nil, vars, coefs, op, k, enforcement)
}

// add_int_sum adds "the weights of the true lits plus the sum of coefs[i] *
// vars[i] (op) k". Check int_sum_fits first.
@(private)
add_int_sum :: proc(
	m: ^Model,
	lits: []Literal,
	weights: []int,
	vars: []Int_Var,
	coefs: []int,
	op: Linear_Op,
	k: int,
	enforcement: []Literal,
) {
	switch op {
	case .Le:
		add_int_sum_le(m, lits, weights, vars, coefs, 1, k, enforcement)
	case .Ge:
		add_int_sum_le(m, lits, weights, vars, coefs, -1, -k, enforcement)
	case .Eq:
		add_int_sum_le(m, lits, weights, vars, coefs, 1, k, enforcement)
		add_int_sum_le(m, lits, weights, vars, coefs, -1, -k, enforcement)
	}
}

// Int_Term is one coefficient on one integer variable, while add_int_sum_le
// normalizes.
@(private)
Int_Term :: struct {
	x:    Int_Var,
	coef: int,
}

// add_int_sum_le normalizes "sign times (the weights of the true lits plus
// the sum of coefs[i] * vars[i]) <= k" and appends it to m.formula.int_linears,
// unless it can never be broken. With no integer terms left, it's a plain
// linear constraint, which the solver handles faster.
@(private)
add_int_sum_le :: proc(
	m: ^Model,
	lits: []Literal,
	weights: []int,
	vars: []Int_Var,
	coefs: []int,
	sign: int,
	k: int,
	enforcement: []Literal,
) {
	// Integer terms: merge repeats, drop zeros.
	terms := make([dynamic]Int_Term, 0, len(vars))
	defer delete(terms)
	for x, i in vars {
		append(&terms, Int_Term{x, sign * (coefs[i] if coefs != nil else 1)})
	}
	slice.sort_by(terms[:], proc(a, b: Int_Term) -> bool {return a.x < b.x})
	j := 0
	for t in terms {
		if j > 0 && terms[j - 1].x == t.x {
			terms[j - 1].coef += t.coef
		} else {
			terms[j] = t
			j += 1
		}
	}
	resize(&terms, j)
	j = 0
	for t in terms {
		if t.coef != 0 {
			terms[j] = t
			j += 1
		}
	}
	resize(&terms, j)

	if len(terms) == 0 {
		add_linear_le(m, lits, weights, sign, k, enforcement)
		return
	}

	// Boolean terms: the same steps as add_linear_le.
	k := k
	bools := make([dynamic]Linear_Term, 0, len(lits))
	defer delete(bools)
	for l, i in lits {
		w := sign * (weights[i] if weights != nil else 1)
		if lit_is_neg(l) {
			k -= w
			append(&bools, Linear_Term{lit_not(l), -w})
		} else {
			append(&bools, Linear_Term{l, w})
		}
	}
	slice.sort_by(bools[:], proc(a, b: Linear_Term) -> bool {return a.lit < b.lit})
	j = 0
	for t in bools {
		if j > 0 && bools[j - 1].lit == t.lit {
			bools[j - 1].weight += t.weight
		} else {
			bools[j] = t
			j += 1
		}
	}
	resize(&bools, j)
	j = 0
	for t in bools {
		switch {
		case t.weight > 0:
			bools[j] = t
		case t.weight < 0:
			k -= t.weight
			bools[j] = Linear_Term{lit_not(t.lit), -t.weight}
		case:
			continue
		}
		j += 1
	}
	resize(&bools, j)

	// Even at its largest the sum fits: nothing to add.
	largest: i128
	for t in bools {
		largest += i128(t.weight)
	}
	for t in terms {
		d := m.formula.int_domains[t.x]
		largest += i128(t.coef) * i128(dom_max(d) if t.coef > 0 else dom_min(d))
	}
	if largest <= i128(k) {
		return
	}

	slice.stable_sort_by(bools[:], proc(a, b: Linear_Term) -> bool {return a.weight > b.weight})

	allocator := clause_allocator(&m.formula)
	c := Int_Linear {
		lits        = make([]Literal, len(bools), allocator),
		weights     = make([]int, len(bools), allocator),
		vars        = make([]Int_Var, len(terms), allocator),
		coefs       = make([]int, len(terms), allocator),
		k           = k,
		enforcement = make([]Literal, len(enforcement) + (1 if m.in_rule else 0), allocator),
	}
	for t, i in bools {
		c.lits[i] = t.lit
		c.weights[i] = t.weight
	}
	for t, i in terms {
		c.vars[i] = t.x
		c.coefs[i] = t.coef
	}
	copy(c.enforcement, enforcement)
	if m.in_rule {
		c.enforcement[len(enforcement)] = m.rules[len(m.rules) - 1].label
	}
	append(&m.formula.int_linears, c)
}

// Snapshot is a solution as the solver had it: the value of each of the
// model's Boolean variables (the solver's own come after them and aren't
// kept), and each integer's value.
@(private)
Snapshot :: struct {
	bools: []bool,
	ints:  []int,
}

// snapshot_make makes room for a solution of m as it is now.
@(private)
snapshot_make :: proc(m: ^Model) -> Snapshot {
	return Snapshot{bools = make([]bool, m.formula.num_vars), ints = make([]int, len(m.ints))}
}

@(private)
snapshot_destroy :: proc(snap: ^Snapshot) {
	delete(snap.bools)
	delete(snap.ints)
}

// snapshot_save copies the solver's solution into snap.
@(private)
snapshot_save :: proc(s: ^Solver, snap: ^Snapshot) {
	for &b, i in snap.bools {
		b = s.values[i] == .True
	}
	for &v, x in snap.ints {
		v = int_value_now(s, Int_Var(x))
	}
}

// model_solution turns snap into a solution of m, indexed by variable. The
// solver's bound literals aren't the model's, so for each integer (the
// objective's own included, so the solution satisfies m's formula) it makes
// the two model literals around its value, [x >= value] and [x >= the next
// value], so that int_value can read it. m grows by at most two Boolean
// variables per integer, and only the first time a value comes up.
@(private)
model_solution :: proc(m: ^Model, snap: Snapshot, allocator := context.allocator) -> []bool {
	for i in 0 ..< len(m.ints) {
		x := Int_Var(i)
		value := snap.ints[x]
		d := m.formula.int_domains[x]
		if value > dom_min(d) {
			int_ge(m, x, value)
		}
		if above, ok := dom_next_ge(d, value + 1); ok {
			int_ge(m, x, above)
		}
	}

	solution := make([]bool, m.formula.num_vars, allocator)
	copy(solution, snap.bools)
	n := len(snap.bools)
	for info, x in m.ints {
		for vl in info.lits {
			if int(lit_var(vl.lit)) >= n {
				solution[lit_var(vl.lit)] = vl.value <= snap.ints[x]
			}
		}
	}
	return solution
}
