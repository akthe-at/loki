package loki

import "base:runtime"

// Linear is a linear constraint over literals: the weights of the true lits
// add up to at most k, while every enforcement literal is true. It's stored
// normalized: every weight is above zero, each variable appears at most once,
// and the largest weights come first.
Linear :: struct {
	lits:        []Literal,
	weights:     []int,
	k:           int,
	enforcement: []Literal,
}

// linear_satisfied reports whether c holds under assignment, which is indexed
// by variable. A constraint with a false enforcement literal always holds.
linear_satisfied :: proc(c: Linear, assignment: []bool) -> bool {
	for l in c.enforcement {
		if !lit_is_true(l, assignment) {
			return true
		}
	}

	sum := 0
	for l, i in c.lits {
		if lit_is_true(l, assignment) {
			sum += c.weights[i]
		}
	}
	return sum <= c.k
}

// Interval is the integers from lo to hi, both included.
Interval :: struct {
	lo, hi: int,
}

// Int_Lit says lit is the bound literal [x >= value]: true exactly when
// integer variable x is at least value. value is one of x's values, above
// its smallest, and lit is a positive literal.
Int_Lit :: struct {
	x:     Int_Var,
	value: int,
	lit:   Literal,
}

// Int_Linear is a linear constraint over Booleans and integers: the weights of
// the true lits plus the sum of coefs[i] * vars[i] is at most k, while every
// enforcement literal is true. It's stored normalized: every weight is above
// zero, largest first, each Boolean variable appears at most once, every coef
// is nonzero, and each integer variable appears at most once.
Int_Linear :: struct {
	lits:        []Literal,
	weights:     []int,
	vars:        []Int_Var,
	coefs:       []int,
	k:           int,
	enforcement: []Literal,
}

// Formula is a problem over num_vars Boolean variables and len(int_domains)
// integer variables: a list of clauses, a list of linear constraints over
// Booleans, and a list over Booleans and integers. Integer variable x takes
// the values of int_domains[x], a sorted list of intervals with gaps between
// them. int_lits lists the bound literals the formula knows about; a solver
// makes more as it needs them.
Formula :: struct {
	clauses:            [dynamic]Clause,
	linears:            [dynamic]Linear,
	num_vars:           u32,
	int_domains:        [dynamic][]Interval,
	int_lits:           [dynamic]Int_Lit,
	int_linears:        [dynamic]Int_Linear,
	int_maxes:          [dynamic]Int_Max,
	int_all_differents: [dynamic]Int_All_Different,
}

// formula_satisfied reports whether every clause and linear constraint in f
// holds under assignment. An integer variable takes the largest value whose
// bound literal is true (its smallest value if none is), and the bound
// literals must agree with each other: [x >= 5] true and [x >= 3] false fails.
// Bound literals at or past len(assignment) are ignored.
formula_satisfied :: proc(f: Formula, assignment: []bool) -> bool {
	for c in f.clauses {
		if !clause_satisfied(c, assignment) {
			return false
		}
	}
	for l in f.linears {
		if !linear_satisfied(l, assignment) {
			return false
		}
	}
	if len(f.int_domains) == 0 {
		return true
	}

	values := make([]int, len(f.int_domains))
	defer delete(values)
	if !formula_int_values(f, assignment, values) {
		return false
	}
	for c in f.int_linears {
		if !int_linear_satisfied(c, assignment, values) {
			return false
		}
	}
	for c in f.int_maxes {
		if c.guard != NO_LITERAL && !lit_is_true(c.guard, assignment) {
			continue
		}
		target := c.target.sign * values[c.target.x]
		reachable := false
		for input in c.inputs {
			if target <= input.sign * values[input.x] {
				reachable = true
				break
			}
		}
		if !reachable {
			return false
		}
	}
	return true
}

// formula_int_values fills values[x] with integer variable x's value under
// assignment, as formula_satisfied reads it, and reports whether the bound
// literals agree with each other.
@(private)
formula_int_values :: proc(f: Formula, assignment: []bool, values: []int) -> bool {
	for d, x in f.int_domains {
		values[x] = d[0].lo
	}
	for il in f.int_lits {
		if int(lit_var(il.lit)) < len(assignment) && lit_is_true(il.lit, assignment) {
			values[il.x] = max(values[il.x], il.value)
		}
	}
	for il in f.int_lits {
		if int(lit_var(il.lit)) < len(assignment) &&
		   !lit_is_true(il.lit, assignment) &&
		   il.value <= values[il.x] {
			return false
		}
	}
	return true
}

// int_linear_satisfied reports whether c holds when the Booleans take
// assignment and integer variable x takes values[x].
int_linear_satisfied :: proc(c: Int_Linear, assignment: []bool, values: []int) -> bool {
	for l in c.enforcement {
		if !lit_is_true(l, assignment) {
			return true
		}
	}
	sum: i128
	for l, i in c.lits {
		if lit_is_true(l, assignment) {
			sum += i128(c.weights[i])
		}
	}
	for x, i in c.vars {
		sum += i128(c.coefs[i]) * i128(values[x])
	}
	return sum <= i128(c.k)
}

// formula_destroy frees the formula's clauses and linear constraints, with the
// allocator they were made with.
formula_destroy :: proc(f: ^Formula) {
	allocator := clause_allocator(f)
	for c in f.clauses {
		delete(c, allocator)
	}
	delete(f.clauses)
	for c in f.linears {
		delete(c.lits, allocator)
		delete(c.weights, allocator)
		delete(c.enforcement, allocator)
	}
	delete(f.linears)
	for d in f.int_domains {
		delete(d, allocator)
	}
	delete(f.int_domains)
	delete(f.int_lits)
	for c in f.int_linears {
		delete(c.lits, allocator)
		delete(c.weights, allocator)
		delete(c.vars, allocator)
		delete(c.coefs, allocator)
		delete(c.enforcement, allocator)
	}
	delete(f.int_linears)
	for c in f.int_maxes {
		delete(c.inputs, f.int_maxes.allocator)
	}
	delete(f.int_maxes)
	for c in f.int_all_differents {
		delete(c.vars, f.int_all_differents.allocator)
	}
	delete(f.int_all_differents)
}

// clause_allocator returns the allocator f's clauses are made with: the one its
// clause list was created with, or context.allocator if it has none yet (the
// list then adopts context.allocator on its first append).
@(private)
clause_allocator :: proc(f: ^Formula) -> runtime.Allocator {
	if f.clauses.allocator.procedure == nil {
		return context.allocator
	}
	return f.clauses.allocator
}
