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

// Formula is a problem over num_vars variables: a list of clauses, and a list
// of linear constraints.
Formula :: struct {
	clauses:  [dynamic]Clause,
	linears:  [dynamic]Linear,
	num_vars: u32,
}

// formula_satisfied reports whether every clause and linear constraint in f
// holds under assignment.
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
	return true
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
