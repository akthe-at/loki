package tests

import loki ".."
import "core:slice"
import "core:strings"
import "core:testing"


// Three nurses, and Monday needs two of them. Alice and Bob are both off on
// Monday, which can't work. Carol's rule is about Tuesday, and has nothing to
// do with it.
@(test)
explain_names_the_clash :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	alice := loki.new_bool_var(&m) // alice works Monday
	bob := loki.new_bool_var(&m)
	carol := loki.new_bool_var(&m)
	carol_tue := loki.new_bool_var(&m)

	monday := []loki.Literal{alice, bob, carol}
	loki.begin_rule(&m, "two on monday")
	loki.add_exactly(&m, monday, 2)
	loki.end_rule(&m)

	loki.begin_rule(&m, "alice off monday")
	loki.add_clause(&m, loki.lit_not(alice))
	loki.end_rule(&m)

	loki.begin_rule(&m, "bob off monday")
	loki.add_clause(&m, loki.lit_not(bob))
	loki.end_rule(&m)

	loki.begin_rule(&m, "carol works tuesday")
	loki.add_clause(&m, carol_tue)
	loki.end_rule(&m)

	result, solution, broken := loki.model_explain(&m)
	defer delete(solution)
	defer delete(broken)
	testing.expect_value(t, result, loki.Result.Unsat)
	testing.expect(t, solution == nil, "Unsat has no solution")
	want := []string{"two on monday", "alice off monday", "bob off monday"}
	ok := len(broken) == len(want)
	for name in want {
		ok &&= slice.contains(broken, name)
	}
	testing.expectf(t, ok, "broken %v, want %v", broken, want)

	r, solved := loki.model_solve(&m)
	defer delete(solved)
	testing.expect_value(t, r, loki.Result.Unsat)
}

// The solve procs keep every rule in force: a rule that makes x true can't be
// dodged by setting its label false.
@(test)
rules_bind_in_every_solve :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_bool_var(&m)
	loki.begin_rule(&m, "x on")
	loki.add_clause(&m, x)
	loki.end_rule(&m)

	result, solution := loki.model_solve(&m)
	defer delete(solution)
	testing.expect_value(t, result, loki.Result.Sat)
	testing.expect(t, loki.lit_is_true(x, solution), "model_solve: x is off")

	r, cost, sol := loki.model_minimize(&m, {lits = {x}})
	defer delete(sol)
	testing.expect_value(t, r, loki.Result.Sat)
	testing.expect_value(t, cost, 1)

	r2, solution2, broken := loki.model_explain(&m)
	defer delete(solution2)
	testing.expect_value(t, r2, loki.Result.Sat)
	testing.expect(t, broken == nil, "Sat has nothing broken")
	// the same solve gives the solution, with every rule in force
	testing.expect(t, loki.lit_is_true(x, solution2), "model_explain: x is off")
	testing.expect(t, loki.formula_satisfied(m.formula, solution2))
	for rule in m.rules {
		testing.expect(
			t,
			loki.lit_is_true(rule.label, solution2),
			"a rule's label is false in the solution",
		)
	}
}

// A model that is Unsat outside any rule blames no rule.
@(test)
explain_unsat_without_rules :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_bool_var(&m)
	loki.add_clause(&m, x)
	loki.add_clause(&m, loki.lit_not(x))
	loki.begin_rule(&m, "x on")
	loki.add_clause(&m, x)
	loki.end_rule(&m)

	result, solution, broken := loki.model_explain(&m)
	defer delete(solution)
	defer delete(broken)
	testing.expect_value(t, result, loki.Result.Unsat)
	testing.expect_value(t, len(broken), 0)
}

// begin_rule copies the name, so the caller can reuse its buffer.
@(test)
rule_keeps_its_own_name :: proc(t: ^testing.T) {
	m: loki.Model
	defer loki.model_destroy(&m)
	x := loki.new_bool_var(&m)

	b := strings.builder_make()
	defer strings.builder_destroy(&b)
	strings.write_string(&b, "x on")
	loki.begin_rule(&m, strings.to_string(b))
	loki.add_clause(&m, x)
	loki.end_rule(&m)
	strings.builder_reset(&b)
	strings.write_string(&b, "XXXX")
	loki.begin_rule(&m, strings.to_string(b))
	loki.add_clause(&m, loki.lit_not(x))
	loki.end_rule(&m)

	_, solution, broken := loki.model_explain(&m)
	defer delete(solution)
	defer delete(broken)
	testing.expectf(t, slice.contains(broken, "x on"), "broken %v, want \"x on\" in it", broken)
}

// Random models of 2 to 6 rules, each a few random clauses over 6 variables,
// against brute force. Sat must match, and on Unsat the broken rules alone
// must already be Unsat.
@(test)
explain_matches_brute_force :: proc(t: ^testing.T) {
	NUM_VARS :: 6
	rng := u64(0x9FB21C651E98DF25)
	next :: proc(state: ^u64, n: int) -> int {
		state^ ~= state^ << 13
		state^ ~= state^ >> 7
		state^ ~= state^ << 17
		return int(state^ % u64(n))
	}
	NAMES := [6]string{"r0", "r1", "r2", "r3", "r4", "r5"}

	for case_i in 0 ..< 300 {
		m: loki.Model
		defer loki.model_destroy(&m)
		vars: [NUM_VARS]loki.Literal
		for &v in vars {
			v = loki.new_bool_var(&m)
		}

		// rules[r]: rule r's clauses as DIMACS-style ints
		num_rules := 2 + next(&rng, 5)
		rules := make([][dynamic][]int, num_rules)
		defer {
			for r in rules {
				for c in r {
					delete(c)
				}
				delete(r)
			}
			delete(rules)
		}
		for r in 0 ..< num_rules {
			loki.begin_rule(&m, NAMES[r])
			for _ in 0 ..< 1 + next(&rng, 3) {
				c := make([]int, 1 + next(&rng, 2))
				lits := make([]loki.Literal, len(c))
				defer delete(lits)
				for &x, i in c {
					v := next(&rng, NUM_VARS) + 1
					x = v if next(&rng, 2) == 0 else -v
					lits[i] = loki.lit_from_dimacs(x)
				}
				append(&rules[r], c)
				loki.add_clause(&m, ..lits)
			}
			loki.end_rule(&m)
		}

		// sat_with reports whether the rules in use can all hold at once
		sat_with :: proc(rules: [][dynamic][]int, use: []bool) -> bool {
			outer: for bits in 0 ..< 1 << NUM_VARS {
				for r, i in rules {
					if !use[i] {
						continue
					}
					for c in r {
						ok := false
						for x in c {
							on := bits & (1 << uint(abs(x) - 1)) != 0
							ok ||= on if x > 0 else !on
						}
						if !ok {
							continue outer
						}
					}
				}
				return true
			}
			return false
		}

		all := make([]bool, num_rules)
		defer delete(all)
		slice.fill(all, true)
		want := loki.Result.Sat if sat_with(rules[:], all) else loki.Result.Unsat

		result, solution, broken := loki.model_explain(&m)
		defer delete(solution)
		defer delete(broken)
		if !testing.expectf(t, result == want, "case %d: got %v, want %v", case_i, result, want) {
			continue
		}
		if result == .Sat {
			continue
		}
		used := make([]bool, num_rules)
		defer delete(used)
		for name in broken {
			i, found := slice.linear_search(NAMES[:num_rules], name)
			if testing.expectf(t, found, "case %d: %q is not a rule", case_i, name) {
				used[i] = true
			}
		}
		testing.expectf(
			t,
			!sat_with(rules[:], used),
			"case %d: broken rules %v hold together",
			case_i,
			broken,
		)
	}
}
