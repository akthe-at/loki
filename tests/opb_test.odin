package tests

import loki ".."
import "core:fmt"
import "core:strings"
import "core:testing"

// A small file with every feature: comments, plain and +/- weights, ~x, a term
// with no weight, >=, = and a constraint that is just a clause.
@(test)
opb_parses_a_small_problem :: proc(t: ^testing.T) {
	text := `* #variable= 4 #constraint= 4 #equal= 1
* a comment
+1 x1 +1 x2 +1 x3 >= 1 ;
x4 +2 x1 -1 ~x3 >= 2 ;
+1 x2 +1 x3 +1 x4 = 2 ;
3 x4 >= 3;
`
	f, err := loki.parse_opb_string(text)
	defer loki.formula_destroy(&f)
	testing.expect_value(t, err, loki.Parse_Error.None)
	testing.expect_value(t, f.num_vars, 4)
	// x1 + x2 + x3 >= 1 and 3 x4 >= 3 are clauses; the other two are sums,
	// and = is two of them
	testing.expect_value(t, len(f.clauses), 2)
	testing.expect_value(t, len(f.linears), 3)

	s := loki.solver_make(&f)
	defer loki.solver_destroy(&s)
	testing.expect_value(t, loki.solve(&s), loki.Result.Sat)
	x := [4]bool{}
	for v, i in s.values {
		x[i] = v == .True
	}
	b := proc(v: bool) -> int {return 1 if v else 0}
	testing.expect(t, x[0] || x[1] || x[2])
	testing.expect(t, 2 * b(x[0]) - b(!x[2]) + b(x[3]) >= 2)
	testing.expect(t, b(x[1]) + b(x[2]) + b(x[3]) == 2)
	testing.expect(t, x[3])
}

// Every OPB error, and an empty formula after each.
@(test)
opb_rejects_bad_files :: proc(t: ^testing.T) {
	H :: "* #variable= 3 #constraint= 1\n"
	cases := []struct {
		text: string,
		want: loki.Parse_Error,
	} {
		{"+1 x1 >= 1 ;\n", .Missing_Header},
		{"* a comment first\n" + H + "+1 x1 >= 1 ;\n", .Missing_Header},
		{"", .Missing_Header},
		{"* #variable= -1 #constraint= 1\n+1 x1 >= 1 ;\n", .Bad_Header},
		{"* #variable= 3 #constraint= many\n", .Bad_Header},
		{H + "+1 x1 >= 1\n", .Missing_Semicolon},
		{H + "+1 x1 <= 1 ;\n", .Bad_Operator},
		{H + "+1 x1 > 1 ;\n", .Bad_Operator},
		{H + ";\n", .Bad_Operator},
		{H + "+1 x1 >= one ;\n", .Bad_Term},
		{H + "+1 y1 >= 1 ;\n", .Bad_Term},
		{H + "+1 x >= 1 ;\n", .Bad_Term},
		{H + "+1 x1a >= 1 ;\n", .Bad_Term},
		{H + "+1 >= 1 ;\n", .Bad_Term},
		{H + "+1 +2 x1 >= 1 ;\n", .Bad_Term},
		{H + "+3 x1 x2 >= 1 ;\n", .Bad_Term}, // a product
		{H + "+1 x0 >= 1 ;\n", .Literal_Out_Of_Range},
		{H + "+1 x4 >= 1 ;\n", .Literal_Out_Of_Range},
		{H + "+1 ~x4 >= 1 ;\n", .Literal_Out_Of_Range},
		{H + "min: +1 x1 ;\n+1 x1 >= 1 ;\n", .Objective_Not_Supported},
		{H + "+99999999999999999999 x1 >= 1 ;\n", .Weight_Too_Large},
		{H + "+1 x1 >= -99999999999999999999 ;\n", .Weight_Too_Large},
		{H + "+4611686018427387904 x1 >= 1 ;\n", .Weight_Too_Large}, // fits an int, over SUM_LIMIT
		{H, .Wrong_Constraint_Count},
		{H + "+1 x1 >= 1 ;\n+1 x2 >= 1 ;\n", .Wrong_Constraint_Count},
	}
	for c in cases {
		f, err := loki.parse_opb_string(c.text)
		testing.expectf(t, err == c.want, "%q: got %v, want %v", c.text, err, c.want)
		testing.expectf(
			t,
			len(f.clauses) == 0 && len(f.linears) == 0,
			"%q: formula not empty",
			c.text,
		)
		loki.formula_destroy(&f)
	}
}

@(test)
opb_missing_file :: proc(t: ^testing.T) {
	f, err := loki.parse_opb("tests/data/no-such-file.opb")
	defer loki.formula_destroy(&f)
	testing.expect_value(t, err, loki.Parse_Error.File_Read)
}

// Edge cases that are fine: Windows line endings, no space before ;, blank
// lines, an empty sum, and a constraint that can't be broken.
@(test)
opb_accepts_odd_but_valid_text :: proc(t: ^testing.T) {
	text := "\n* #variable= 2 #constraint= 4\r\n+1 x1 >= 1;\r\n\n >= 0 ;\n+1 x1 +1 x2 >= 0 ;\n-1 x2 >= -1 ;\n"
	f, err := loki.parse_opb_string(text)
	defer loki.formula_destroy(&f)
	testing.expect_value(t, err, loki.Parse_Error.None)
	testing.expect_value(t, len(f.clauses), 1)
	testing.expect_value(t, len(f.linears), 0)

	// an empty sum that must reach 1 can't: Unsat
	g, err2 := loki.parse_opb_string("* #variable= 1 #constraint= 1\n >= 1 ;\n")
	defer loki.formula_destroy(&g)
	testing.expect_value(t, err2, loki.Parse_Error.None)
	s := loki.solver_make(&g)
	defer loki.solver_destroy(&s)
	testing.expect_value(t, loki.solve(&s), loki.Result.Unsat)
}

// Random OPB files against brute force over the constraints as written: Sat
// must match, and every Sat answer must hold. Weights -3..3, some terms
// negated, some with no weight, >= and =.
@(test)
opb_matches_brute_force :: proc(t: ^testing.T) {
	NUM_VARS :: 6
	Term :: struct {
		w:   int,
		var: int, // 1-based
		neg: bool,
	}
	Con :: struct {
		terms: [dynamic]Term,
		eq:    bool,
		k:     int,
	}
	holds :: proc(cons: []Con, bits: int) -> bool {
		for c in cons {
			sum := 0
			for term in c.terms {
				on := bits & (1 << uint(term.var - 1)) != 0
				if on != term.neg {
					sum += term.w
				}
			}
			if c.eq && sum != c.k || !c.eq && sum < c.k {
				return false
			}
		}
		return true
	}
	rng := u64(0x2545F4914F6CDD1D)
	next :: proc(state: ^u64, n: int) -> int {
		state^ ~= state^ << 13
		state^ ~= state^ >> 7
		state^ ~= state^ << 17
		return int(state^ % u64(n))
	}

	sat, unsat := 0, 0
	for case_i in 0 ..< 400 {
		cons := make([]Con, 1 + next(&rng, 5))
		defer {
			for c in cons {
				delete(c.terms)
			}
			delete(cons)
		}
		b := strings.builder_make()
		defer strings.builder_destroy(&b)
		fmt.sbprintf(&b, "* #variable= %d #constraint= %d\n", NUM_VARS, len(cons))
		for &c in cons {
			for _ in 0 ..< 1 + next(&rng, 4) {
				term := Term{next(&rng, 7) - 3, 1 + next(&rng, NUM_VARS), next(&rng, 3) == 0}
				append(&c.terms, term)
				lit := "~x" if term.neg else "x"
				if term.w == 1 && next(&rng, 2) == 0 && len(c.terms) == 1 {
					fmt.sbprintf(&b, "%s%d ", lit, term.var) // no weight
				} else {
					fmt.sbprintf(&b, "%+d %s%d ", term.w, lit, term.var)
				}
			}
			c.eq = next(&rng, 4) == 0
			c.k = next(&rng, 7) - 2
			fmt.sbprintf(&b, "%s %d ;\n", "=" if c.eq else ">=", c.k)
		}
		text := strings.to_string(b)

		want := loki.Result.Unsat
		for bits in 0 ..< 1 << NUM_VARS {
			if holds(cons, bits) {
				want = .Sat
				break
			}
		}

		f, err := loki.parse_opb_string(text)
		defer loki.formula_destroy(&f)
		if !testing.expectf(t, err == nil, "case %d: %v\n%s", case_i, err, text) {
			continue
		}
		s := loki.solver_make(&f)
		defer loki.solver_destroy(&s)
		got := loki.solve(&s)
		if !testing.expectf(
			t,
			got == want,
			"case %d: got %v, want %v\n%s",
			case_i,
			got,
			want,
			text,
		) {
			continue
		}
		if got == .Sat {
			sat += 1
			bits := 0
			for v, i in s.values {
				if v == .True {
					bits |= 1 << uint(i)
				}
			}
			testing.expectf(
				t,
				holds(cons, bits),
				"case %d: the answer breaks a constraint\n%s",
				case_i,
				text,
			)
		} else {
			unsat += 1
		}
	}
	testing.expectf(t, sat > 50 && unsat > 50, "only %d Sat and %d Unsat", sat, unsat)
}
