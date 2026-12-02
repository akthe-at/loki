package loki

import "core:os"
import "core:strconv"
import "core:strings"


// Parse_Error is the reason parsing failed. None (zero value) means
// success, so callers can test err != nil.
Parse_Error :: enum {
	None,
	File_Read,
	Missing_Header,
	Bad_Header,
	Bad_Literal,
	Literal_Out_Of_Range,
	Unterminated_Clause,
	Wrong_Clause_Count,
	// OPB only (see parse_opb_string)
	Bad_Term, // a weight or literal that isn't one, or a product of literals
	Bad_Operator, // not >= or =
	Missing_Semicolon,
	Objective_Not_Supported, // a min: line, which parse_opb_string doesn't read (parse_opb_model_string does)
	Duplicate_Objective, // a second min: line
	Weight_Too_Large, // over SUM_LIMIT, alone or added up
	Wrong_Constraint_Count,
}

// MAX_DIMACS_VARS is the most variables a header may declare: literal 2v + 1
// of the last variable has to fit in a u32.
MAX_DIMACS_VARS :: 1 << 31

// parse_dimacs_string parses DIMACS CNF text. It needs exactly one header,
// "p cnf <num_vars> <num_clauses>", before the first clause, and exactly
// num_clauses clauses. The clauses are allocated with allocator. On success the
// caller owns the returned formula and frees it with formula_destroy. On error
// the returned formula is empty.
parse_dimacs_string :: proc(
	text: string,
	allocator := context.allocator,
) -> (
	f: Formula,
	err: Parse_Error,
) {
	parsed := Formula {
		clauses = make([dynamic]Clause, allocator),
	}
	seen_header := false
	num_clauses := 0
	rest := text
	current := make([dynamic]Literal, allocator)
	defer delete(current)
	// On any error, free the clauses parsed so far.
	defer if err != nil {
		formula_destroy(&parsed)
	}

	for line in strings.split_lines_iterator(&rest) {
		if len(line) == 0 || strings.starts_with(line, "c") {
			// skip blank lines and comments
			continue
		}

		if strings.starts_with(line, "%") {
			break
		}
		// Header: exactly "p cnf <num_vars> <num_clauses>", once.
		if strings.starts_with(line, "p") {
			if seen_header {return {}, .Bad_Header}
			header := line
			words: [4]string
			count := 0
			for w in strings.fields_iterator(&header) {
				if count == len(words) {return {}, .Bad_Header}
				words[count] = w
				count += 1
			}
			if count != 4 || words[0] != "p" || words[1] != "cnf" {return {}, .Bad_Header}
			vars, vars_ok := strconv.parse_int(words[2])
			clauses, clauses_ok := strconv.parse_int(words[3])
			if !vars_ok || !clauses_ok || vars < 0 || vars > MAX_DIMACS_VARS || clauses < 0 {
				return {}, .Bad_Header
			}
			parsed.num_vars = u32(vars)
			num_clauses = clauses
			seen_header = true
			continue
		}
		// Every line that reaches here is a clause line.
		if !seen_header {return {}, .Missing_Header}

		words := line
		for word in strings.fields_iterator(&words) {
			lit, ok := strconv.parse_int(word)
			if !ok {return {}, .Bad_Literal}
			if lit == 0 {
				// finish the current clause
				append(&parsed.clauses, current[:])
				current = make([dynamic]Literal, allocator)
			} else {
				if abs(lit) > int(parsed.num_vars) {return {}, .Literal_Out_Of_Range}
				append(&current, lit_from_dimacs(lit))
			}
		}
	}
	if !seen_header {
		return {}, .Missing_Header
	}
	if len(current) > 0 {
		return {}, .Unterminated_Clause
	}
	if len(parsed.clauses) != num_clauses {
		return {}, .Wrong_Clause_Count
	}
	return parsed, nil
}

// parse_dimacs reads a DIMACS CNF file. The clauses are allocated with allocator.
// On success the caller owns the returned formula and frees it with
// formula_destroy. On error the returned formula is empty.
parse_dimacs :: proc(
	path: string,
	allocator := context.allocator,
) -> (
	f: Formula,
	err: Parse_Error,
) {
	data, read_error := os.read_entire_file(path, context.allocator)
	if read_error != nil {
		return {}, .File_Read
	}
	defer delete(data)

	return parse_dimacs_string(string(data), allocator)
}
