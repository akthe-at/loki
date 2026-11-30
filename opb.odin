package loki

import "core:os"
import "core:strconv"
import "core:strings"

// parse_opb_string parses a pseudo-Boolean decision problem in OPB format (the
// PB competition's): a header line "* #variable= n #constraint= m", then
// exactly m constraints, one per line, like
//
//	+2 x1 -1 ~x3 +1 x4 >= 2 ;
//
// Each term is a weight and a literal: xi is variable i (1 to n), ~xi its
// negation. As gophersat does, a literal with no weight counts once. The
// operator is >= or =, and the line ends with ;. Lines starting with * are
// comments. An objective line (min:) is refused with .Objective_Not_Supported,
// and a product of literals (3 x1 x2) with .Bad_Term.
//
// x1 is variable 0, so a solution's value for xi is solution[i - 1]. The
// constraints are allocated with allocator. On success the caller owns the
// formula and frees it with formula_destroy. On error it is empty.
parse_opb_string :: proc(
	text: string,
	allocator := context.allocator,
) -> (
	f: Formula,
	err: Parse_Error,
) {
	m := Model {
		formula = Formula {
			clauses = make([dynamic]Clause, allocator),
			linears = make([dynamic]Linear, allocator),
		},
	}
	defer if err != nil {
		formula_destroy(&m.formula)
	}
	lits := make([dynamic]Literal)
	defer delete(lits)
	weights := make([dynamic]int)
	defer delete(weights)

	seen_header := false
	num_constraints := 0
	found := 0
	rest := text
	for raw in strings.split_lines_iterator(&rest) {
		line := strings.trim_space(raw)
		if len(line) == 0 {
			continue
		}
		if !seen_header {
			num_vars: int
			num_vars, num_constraints = parse_opb_header(line) or_return
			m.formula.num_vars = u32(num_vars)
			seen_header = true
			continue
		}
		if line[0] == '*' {
			continue
		}
		if strings.has_prefix(line, "min:") {
			return {}, .Objective_Not_Supported
		}
		if line[len(line) - 1] != ';' {
			return {}, .Missing_Semicolon
		}

		// Split off the operator and right-hand side: the last two words.
		words := strings.fields(line[:len(line) - 1])
		defer delete(words)
		if len(words) < 2 {
			return {}, .Bad_Operator
		}
		op: Linear_Op
		switch words[len(words) - 2] {
		case ">=":
			op = .Ge
		case "=":
			op = .Eq
		case:
			return {}, .Bad_Operator
		}
		k := parse_opb_number(words[len(words) - 1]) or_return

		// The terms: [weight] literal, never two literals in a row.
		clear(&lits)
		clear(&weights)
		after_literal := false
		for i := 0; i < len(words) - 2; i += 1 {
			w := 1
			word := words[i]
			if word[0] != 'x' && word[0] != '~' {
				w = parse_opb_number(word) or_return
				i += 1
				if i == len(words) - 2 {
					return {}, .Bad_Term
				}
				word = words[i]
			} else if after_literal {
				return {}, .Bad_Term // a product, like 3 x1 x2
			}
			l := parse_opb_literal(word, int(m.formula.num_vars)) or_return
			append(&lits, l)
			append(&weights, w)
			after_literal = true
		}
		if !sum_fits(weights[:], len(weights), k) {
			return {}, .Weight_Too_Large
		}

		// At least k, where every weight alone reaches k: a plain clause.
		is_clause := op == .Ge && k >= 1
		for w in weights {
			is_clause &&= w >= k
		}
		if is_clause {
			add_clause(&m, ..lits[:])
		} else {
			add_linear(&m, lits[:], weights[:], op, k)
		}
		found += 1
	}
	if !seen_header {
		return {}, .Missing_Header
	}
	if found != num_constraints {
		return {}, .Wrong_Constraint_Count
	}
	delete(m.rules)
	return m.formula, nil
}

// parse_opb reads an OPB file; see parse_opb_string.
parse_opb :: proc(path: string, allocator := context.allocator) -> (f: Formula, err: Parse_Error) {
	data, read_error := os.read_entire_file(path, context.allocator)
	if read_error != nil {
		return {}, .File_Read
	}
	defer delete(data)

	return parse_opb_string(string(data), allocator)
}

// parse_opb_header reads "* #variable= n #constraint= m", which may go on with
// more counts (#equal= and so on) that loki doesn't need.
@(private)
parse_opb_header :: proc(line: string) -> (num_vars, num_constraints: int, err: Parse_Error) {
	if line[0] != '*' {
		return 0, 0, .Missing_Header
	}
	words: [5]string
	count := 0
	rest := line
	for w in strings.fields_iterator(&rest) {
		if count == len(words) {
			break
		}
		words[count] = w
		count += 1
	}
	if count < 5 || words[0] != "*" || words[1] != "#variable=" || words[3] != "#constraint=" {
		return 0, 0, .Missing_Header
	}
	vars, vars_ok := strconv.parse_int(words[2], 10)
	cons, cons_ok := strconv.parse_int(words[4], 10)
	if !vars_ok || !cons_ok || vars < 0 || vars > MAX_DIMACS_VARS || cons < 0 {
		return 0, 0, .Bad_Header
	}
	return vars, cons, nil
}

// parse_opb_number reads a weight or right-hand side like 3, +3 or -3. A number
// too big for an int is .Weight_Too_Large; anything else that isn't a number is
// .Bad_Term.
@(private)
parse_opb_number :: proc(word: string) -> (n: int, err: Parse_Error) {
	value, ok := strconv.parse_int(word, 10)
	if ok {
		return value, nil
	}
	digits := strings.trim_left(word, "+-")
	if len(digits) > 0 && len(digits) >= len(word) - 1 {
		all_digits := true
		for c in digits {
			all_digits &&= '0' <= c && c <= '9'
		}
		if all_digits {
			return 0, .Weight_Too_Large
		}
	}
	return 0, .Bad_Term
}

// parse_opb_literal reads xi or ~xi, for i from 1 to num_vars.
@(private)
parse_opb_literal :: proc(word: string, num_vars: int) -> (l: Literal, err: Parse_Error) {
	negated := strings.has_prefix(word, "~")
	name := word[1:] if negated else word
	if len(name) < 2 || name[0] != 'x' {
		return 0, .Bad_Term
	}
	for c in name[1:] {
		if c < '0' || c > '9' {
			return 0, .Bad_Term
		}
	}
	i, ok := strconv.parse_int(name[1:], 10)
	if !ok || i < 1 || i > num_vars {
		return 0, .Literal_Out_Of_Range
	}
	return lit_from_dimacs(-i if negated else i), nil
}
