package loki

import "base:intrinsics"
import "base:runtime"
import "core:slice"
import "core:time"

// LOKI_PROFILE turns on timing of propagate, pick_unassigned and analyze.
// Build with -define:LOKI_PROFILE=true; normal builds compile no timing code.
LOKI_PROFILE :: #config(LOKI_PROFILE, false)

// NO_REASON is the sentinel for "no clause": no implying reason or no conflict.
@(private)
NO_REASON :: Cref(max(u32))

// Cref names a clause by its offset into Solver.arena.
@(private)
Cref :: distinct u32

// LINEAR_BIT marks a reason or conflict that isn't a clause: a linear
// constraint, whose index in formula.linears is the other bits, or, with
// INT_BIT too, an integer linear constraint (see int_solver.odin, which also
// has CHAIN_REASON and PAIR_CONFLICT). clause_alloc keeps the arena below
// 1 << 31, so a clause's Cref never has this bit.
@(private)
LINEAR_BIT :: Cref(1) << 31

// Lin_Watch says: linear constraint con has a term with this weight on the
// watched literal.
@(private)
Lin_Watch :: struct {
	con:    u32,
	weight: int,
}

// Every clause in the arena is a 2-word header followed by its literals.
// Word 0 holds the size and three flags.
// Word 1 holds the LBD, or while `arena_compact` runs, the clause's new Cref.
@(private)
HEADER_WORDS :: 2

@(private)
SIZE_MASK :: u32(1 << 29) - 1

@(private)
LEARNED_BIT :: u32(1) << 29

@(private)
DELETED_BIT :: u32(1) << 30

@(private)
RELOCATED_BIT :: u32(1) << 31

// COMPACT_FRAC is the share of wasted arena words that triggers arena_compact
// (MiniSat's garbage_frac).
@(private)
COMPACT_FRAC :: 0.20

// LBool is a lifted Boolean: True, False, or Undef (the zero value, unassigned).
LBool :: enum u8 {
	Undef,
	True,
	False,
}

// Result is the outcome of a solve attempt. Unknown (zero value) means no
// answer was produced (e.g. the input failed to parse).
Result :: enum {
	Unknown,
	Sat,
	Unsat,
}

// Restart_Schedule chooses when the solver restarts. Geometric restarts
// after restart_unit conflicts, then grows by 1.5x each time.
// Luby restarts after restart_unit * luby(i) conflicts: (ie: 1, 1, 2, 1, 1, 2, 4)...
// solver_make picks Geometric for plain SAT and Luby when the formula has
// linear constraints: measured on 21 CNF files, Luby is 55% slower; on
// problems with sums, geometric's ever longer runs can leave a search stuck
// for minutes where Luby finishes in seconds.
Restart_Schedule :: enum {
	Geometric,
	Luby,
}

// Minimize_Mode chooses how analyze shortens each learned clause (MiniSat's
// ccmin-mode 0/1/2). None keeps the 1UIP clause, Local drops literals whose
// reason is already covered by the clause, and Recursive follows reasons
// further back.
Minimize_Mode :: enum {
	None,
	Local,
	Recursive,
}

// Watch is one entry in a literal's watch list: clause cref watches this literal,
// and propagate visits it when the literal becomes false. blocker is another
// literal of the clause; if it is true, the clause is satisfied and propagate
// skips it without reading the arena. binary marks a 2-literal clause, whose
// blocker is its only other literal. Packed into 8 bytes, so cref has 31 bits.
@(private)
Watch :: bit_field u64 {
	cref:    Cref    | 31,
	binary:  bool    | 1,
	blocker: Literal | 32,
}
#assert(size_of(Watch) == 8)

@(private)
Victim_Candidate :: struct {
	cr:  Cref,
	lbd: int,
}


// Solver holds the state of one CDCL search over a Formula.
//
// Settings (set after solver_make, before solve): phase_saving,
// restart_schedule, restart_unit, reduce_first, reduce_inc, minimize, and
// linearization_level (0 turns the LP relaxation off).
// Limits (also settings, each 0 or nil for none): max_conflicts,
// max_deterministic_time and time_limit count from the start of each solve
// call, and stop is a flag another thread can set to end the search. Only
// time_limit and stop depend on the clock: the same solve with the other
// limits does the same search every time. A solve that hits a limit returns .Unknown, and
// the solver can be used again.
// Statistics (read after solve): conflicts, decisions, restarts, clauses_deleted,
// reductions, max_literals, and tot_literals; len(learnts) is the number of
// live learned clauses, and learned_lbd_stats summarizes them.
// prop_time, pick_time and analyze_time are filled in only in LOKI_PROFILE builds.
// On .Sat, values hold the assignment: the formula's num_vars variables first,
// then any bound literals the solver made for itself (see int_solver.odin).
// On .Unsat from solve_with_assumptions, failed_assumptions holds the assumptions to blame.
// All other fields are internal.
Solver :: struct {
	check_rounding:         bool,
	initial_trace:          ^Search,
	propagated:             int,
	// Internal
	formula:                ^Formula,
	allocator:              runtime.Allocator, // for the solver's own state
	values:                 [dynamic]LBool,
	analyze_stack:          [dynamic]Literal,
	arena:                  [dynamic]u32,
	seen_to_clear:          [dynamic]Literal,
	trail:                  [dynamic]Literal,
	level_starts:           [dynamic]int,
	watches:                [dynamic][dynamic]Watch,
	learnts:                [dynamic]Cref,
	learnt_buffer:          [dynamic]Literal,
	wasted:                 int,
	qhead:                  int,
	levels:                 [dynamic]int,
	reasons:                [dynamic]Cref,
	seen:                   [dynamic]bool,
	lbd_levels:             [dynamic]bool,
	polarity:               [dynamic]bool,
	activity:               [dynamic]f64,
	order:                  Var_Heap, // unassigned variables by activity; see heap.odin
	proven_unsat:           bool, // Unsat without assumptions: every later solve is Unsat too
	assumptions:            []Literal, // current solve's assumptions
	slack:                  []int, // per linear: k minus the weights of its true terms before qhead
	lin_watches:            [dynamic][dynamic]Lin_Watch, // by literal: the linear terms on it
	trail_pos:              [dynamic]int, // by variable: where it sits on the trail
	explain_buffer:         [dynamic]Literal, // the last linear explanation
	has_linears:            bool,
	// Integers (see int_solver.odin)
	has_ints:               bool,
	int_lb:                 []int, // by Int_Var: bounds, counting the trail before qhead
	int_ub:                 []int,
	max_var_watches:        [][dynamic]int,
	max_guard_watches:      [][dynamic]int,
	max_reasons:            [dynamic]Max_Reason,
	max_conflict:           Max_Reason,
	all_diff_reasons:       [dynamic][]Literal,
	all_diff_conflict:      []Literal,
	int_lb_entry:           []i32, // by Int_Var: its latest int_trail entry per side, or -1
	int_ub_entry:           []i32,
	int_phase:              []Maybe(int), // by Int_Var: the value to try first (see solver_set_int_phase)
	int_trail:              [dynamic]Int_Entry,
	int_enc:                [][dynamic]Value_Lit, // by Int_Var: its bound literals, by value
	int_var_watches:        [][dynamic]Int_Watch, // by Int_Var: the constraints it's a term of
	int_lit_watches:        [dynamic][dynamic]Int_Watch, // by literal: Boolean terms and enforcement
	int_minact:             []int, // by integer linear: smallest sum the bounds allow
	int_max_range:          []int, // by integer linear: largest abs(coef) * (hi - lo) of a term
	int_woken:              [dynamic]u32,
	bound_of:               [dynamic]Bound_Ref, // by variable: the bound literal it is, if any
	chain_from:             [dynamic]Literal, // by variable: the neighbour behind a CHAIN_REASON
	pair_conflict:          [2]Literal,
	chain_buffer:           [2]Literal,
	// The LP relaxation (see lp_solver.odin)
	has_lp:                 bool,
	lp_ready:               bool, // lp_init has run
	lp_objective:           i32, // the integer variable the LP minimizes, or -1
	lp_has_solution:        bool, // the last LP solve ended at an optimum: lp.x guides decisions
	lp:                     LP,
	lp_cols:                [dynamic]LP_Col,
	lp_col_of_var:          []i32, // by variable: its column, or -1
	lp_col_of_int:          []i32, // by Int_Var: its column, or -1
	lp_rows:                [dynamic]LP_Row,
	lp_waiting:             [dynamic]LP_Row, // rows not in the LP until its solution breaks them
	lp_violated:            [dynamic]LP_Violated, // scratch for lp_add_violated
	lp_row_cols:            [dynamic]int,
	lp_row_coefs:           [dynamic]int,
	lp_pool:                [dynamic]Int_Linear, // constraints the LP derived, reasons for now
	lp_pool_level:          [dynamic]int, // by pool entry: the level it was made at
	lp_conflict:            [dynamic]Literal,
	lp_acc:                 []i128, // scratch, by column
	lp_marked:              []bool, // scratch, by column: in lp_touched (see lp_combine)
	lp_touched:             [dynamic]int,
	var_inc:                f64,
	// Result of the last solve
	failed_assumptions:     [dynamic]Literal,
	//Statistics
	conflicts:              int,
	decisions:              int,
	restarts:               int,
	clauses_deleted:        int,
	reductions:             int,
	max_literals:           int,
	tot_literals:           int,
	// LOKI_PROFILE counts dequeued assignments and 1UIP resolution inputs.
	profile_propagated:     int,
	profile_reasons:        int,
	profile_reason_lits:    int,
	profile_max_reason:     int,
	profile_linear_time:    time.Duration,
	prop_time:              time.Duration,
	pick_time:              time.Duration,
	analyze_time:           time.Duration,
	lp_calls:               int, // LP solves
	lp_cut_round_done:      bool, // root separation has already run
	lp_rows_added:          int, // waiting rows moved into the LP
	lp_root_loaded:         bool, // .Full root policies: the waiting rows are in
	lp_root_spent:          int, // .Full root policies: LP work spent at level 0
	lp_root_allowance:      int, // .Full root policies: the LP work level 0 may take (see lp_root_allowance)
	lp_root_end:            int, // the LP work this call stops at, or 0
	lp_time:                time.Duration, // spent in the LP since the solver was made (wall clock; only reported)
	lp_stats:               LP_Stats,
	lp_prunes:              int, // LP solves that found a conflict or tightened a bound
	lns_profile:            Lns_Profile,
	search_work:            int, // work counted for deterministic_time (see SEARCH_WORK_SECONDS)
	// Settings
	phase_saving:           bool,
	restart_schedule:       Restart_Schedule,
	restart_unit:           int,
	reduce_first:           int,
	reduce_inc:             int,
	minimize:               Minimize_Mode,
	linearization_level:    int, // 0: no LP; 1 (default): an LP over every sum when there are integer constraints (an objective is one); 2: also when every sum is Boolean
	lp_extra_rows:          bool, // clause rows added at level 1
	ranked_lb:              ^int, // collect only from the unrestricted final round
	lp_branch:              bool, // refresh the relaxation at fractional branches and conflicts
	lp_branch_next:         int, // next column when completing a relaxation point
	lp_refresh:             bool, // one LP call at the next goal
	lp_clauses:             bool, // opt in to extra clause rows and setup accounting
	lp_phase:               bool, // try each Boolean first at the value the LP's last optimum gives it (see lp_decision); off by default
	lp_root:                LP_Root_Policy, // how the LP runs at level 0 (see LP_Root_Policy); .Capped by default
	// Limits
	max_conflicts:          int, // per solve call; 0 for no limit
	max_deterministic_time: f64, // per solve call, in deterministic_time's units; 0 for no limit
	time_limit:             time.Duration, // per solve call; 0 for no limit
	stop:                   ^bool, // set to true (from any thread) to stop; read atomically
	// The current solve's limits, for propagate (see limit_reached)
	limits_armed:           bool,
	work_end:               f64, // deterministic time to stop at; 0 for none
	deadline:               time.Tick, // zero for none
}

// PROPAGATE_CHECK is how much search work propagate does between looks at
// the limits (about 7 µs of deterministic time). It looks between literals,
// as CP-SAT does between propagation steps, so one literal's watch list can
// run past a limit.
@(private)
PROPAGATE_CHECK :: 1024

// limit_reached reports whether the current solve has used its deterministic
// time or its time, or was asked to stop. (Conflicts can't run out inside
// propagate.)
@(private)
limit_reached :: proc(s: ^Solver) -> bool {
	if s.work_end > 0 && deterministic_time(s) >= s.work_end {
		return true
	}
	if s.deadline != {} && time.tick_diff(s.deadline, time.tick_now()) >= 0 {
		return true
	}
	return s.stop != nil && intrinsics.atomic_load(s.stop)
}

// solver_make creates a solver for f. The solver keeps a pointer to f, so f
// must outlive it; release the solver with solver_destroy. Everything the
// solver allocates, including the clause arena that holds a copy of f's clauses
// and every learned clause, uses allocator. solve never changes f.
solver_make :: proc(f: ^Formula, allocator := context.allocator) -> Solver {
	s := Solver {
		formula             = f,
		allocator           = allocator,
		var_inc             = 1.0,
		reduce_first        = 2000,
		reduce_inc          = 300,
		restart_schedule    = .Luby if len(f.linears) > 0 else .Geometric,
		minimize            = .Recursive,
		restart_unit        = 100,
		linearization_level = 1,
		lp_objective        = -1,
		phase_saving        = true,
		watches             = make([dynamic][dynamic]Watch, 2 * f.num_vars, allocator),
		values              = make([dynamic]LBool, f.num_vars, allocator),
		seen                = make([dynamic]bool, f.num_vars, allocator),
		lbd_levels          = make([dynamic]bool, f.num_vars + 1, allocator),
		levels              = make([dynamic]int, f.num_vars, allocator),
		reasons             = make([dynamic]Cref, f.num_vars, allocator),
		activity            = make([dynamic]f64, f.num_vars, allocator),
		polarity            = make([dynamic]bool, f.num_vars, allocator),
		arena               = make([dynamic]u32, allocator),
		analyze_stack       = make([dynamic]Literal, allocator),
		seen_to_clear       = make([dynamic]Literal, allocator),
		trail               = make([dynamic]Literal, allocator),
		level_starts        = make([dynamic]int, allocator),
		learnts             = make([dynamic]Cref, allocator),
		learnt_buffer       = make([dynamic]Literal, allocator),
		failed_assumptions  = make([dynamic]Literal, allocator),
		slack               = make([]int, len(f.linears), allocator),
		lin_watches         = make([dynamic][dynamic]Lin_Watch, 2 * f.num_vars, allocator),
		trail_pos           = make([dynamic]int, f.num_vars, allocator),
		explain_buffer      = make([dynamic]Literal, allocator),
		has_linears         = len(f.linears) > 0,
		has_ints            = len(f.int_domains) > 0,
		int_lit_watches     = make([dynamic][dynamic]Int_Watch, 2 * f.num_vars, allocator),
		bound_of            = make([dynamic]Bound_Ref, f.num_vars, allocator),
		chain_from          = make([dynamic]Literal, f.num_vars, allocator),
	}
	for &w in s.int_lit_watches {
		w = make([dynamic]Int_Watch, allocator)
	}
	for &b in s.bound_of {
		b.x = -1
	}
	for &w in s.watches {
		w = make([dynamic]Watch, allocator)
	}
	for &w in s.lin_watches {
		w = make([dynamic]Lin_Watch, allocator)
	}

	for c in f.clauses {
		switch len(c) {
		case 0:
			// empty clause
			s.proven_unsat = true
		case 1:
			switch lit_value(&s, c[0]) {
			case .False:
				s.proven_unsat = true
			case .True:
			// nothing to do
			case .Undef:
				assign(&s, c[0], NO_REASON)
			}
		case:
			attach(&s, clause_alloc(&s, c, learned = false, lbd = 0))
		}
	}

	for c, ci in f.linears {
		s.slack[ci] = c.k
		for l, i in c.lits {
			append(&s.lin_watches[l], Lin_Watch{con = u32(ci), weight = c.weights[i]})
		}

		// Weight 0: an enforcement literal changes no sum, but when it becomes
		// true the constraint may switch on, so it needs checking.
		for e in c.enforcement {
			append(&s.lin_watches[e], Lin_Watch{con = u32(ci), weight = 0})
		}
	}

	// propagate checks a constraint when one of its literals becomes true. A
	// constraint can need work before any does (k < 0, or a term heavier than
	// k), so check each one once here.
	for _, ci in f.linears {
		check := linear_check(&s, u32(ci))
		if check != NO_REASON {
			s.proven_unsat = true
		}
	}

	for &v in s.polarity {
		v = true
	}

	// Every variable starts unassigned, so every variable starts in the heap.
	heap_init(&s.order, f.num_vars, allocator)
	for v in 0 ..< f.num_vars {
		heap_insert(&s.order, s.activity[:], Var(v))
	}

	// After the heap: checking a constraint can make bound literals.
	if !int_init(&s) || !max_init(&s) || !all_diff_init(&s) {
		s.proven_unsat = true
	}
	return s
}

// solver_destroy frees the solver's internal state. It does not free the formula.
solver_destroy :: proc(s: ^Solver) {
	when LOKI_LNS_PROFILE {profile_destroy(&s.lns_profile)}
	// Slices don't remember their allocator, so they're freed with s.allocator.
	// Dynamic arrays do, so a plain delete is enough.
	delete(s.values)
	delete(s.trail)
	delete(s.level_starts)
	// delete the inner before the outer
	for v in s.watches {
		delete(v)
	}
	delete(s.watches)
	delete(s.reasons)
	delete(s.levels)
	delete(s.lbd_levels)
	delete(s.seen)
	delete(s.activity)
	delete(s.polarity)
	delete(s.learnts)
	delete(s.learnt_buffer)
	delete(s.failed_assumptions)
	delete(s.seen_to_clear)
	delete(s.analyze_stack)
	delete(s.arena)
	delete(s.slack, s.allocator)
	for w in s.lin_watches {
		delete(w)
	}
	delete(s.lin_watches)
	delete(s.trail_pos)
	delete(s.explain_buffer)
	for w in s.int_lit_watches {
		delete(w)
	}
	delete(s.int_lit_watches)
	delete(s.bound_of)
	delete(s.chain_from)
	max_destroy(s)
	all_diff_destroy(s)
	int_destroy(s)
	lp_destroy_state(s)
	heap_destroy(&s.order)
}

// clause_alloc copies lits into the arena behind a two-word header (size and
// flags, then the LBD) and returns the new clause's
// Cref. Appending can move the arena, so any slice from clause_lits is
// invalid afterwards.
@(private)
clause_alloc :: proc(s: ^Solver, lits: []Literal, learned: bool, lbd: int) -> Cref {
	assert(len(s.arena) < 1 << 31, "arena too big for a Watch's 31-bit cref")

	cr := Cref(len(s.arena))
	word0 := u32(len(lits))
	if learned {
		word0 |= LEARNED_BIT
	}
	append(&s.arena, word0)
	append(&s.arena, u32(lbd))
	for l in lits {
		append(&s.arena, u32(l))
	}
	return cr
}

// attach watches cr's first two literals, so propagate visits cr when either becomes false.
// A binary clause's watches are marked binary, so propagate can use
// the blocker alone and skip reading the arena.
@(private)
attach :: proc(s: ^Solver, cr: Cref) {
	lits := clause_lits(s, cr)
	binary := len(lits) == 2
	append(&s.watches[lits[0]], Watch{cref = cr, blocker = lits[1], binary = binary})
	append(&s.watches[lits[1]], Watch{cref = cr, blocker = lits[0], binary = binary})

}

// clause_lits returns cr's literals as a view into the arena, not a copy.
// The slice is invalid after the next clause_alloc or arena_compact, which
// can move the arena.
@(private)
clause_lits :: proc(s: ^Solver, cr: Cref) -> []Literal {
	size := int(s.arena[cr] & SIZE_MASK)
	start := int(cr) + HEADER_WORDS
	return transmute([]Literal)s.arena[start:start + size]
}

// clause_learned reports whether cr was learned during the search vs copied from the formula.
@(private)
clause_learned :: proc(s: ^Solver, cr: Cref) -> bool {
	return s.arena[cr] & LEARNED_BIT != 0
}

// clause_deleted reports whether reduce_db has deleted cr. Its words stay in
// the arena, marked, until arena_compact squeezes them out.
@(private)
clause_deleted :: proc(s: ^Solver, cr: Cref) -> bool {
	return s.arena[cr] & DELETED_BIT != 0
}

// clause_lbd returns the LBD stored in cr's header: 0 for original clauses.
@(private)
clause_lbd :: proc(s: ^Solver, cr: Cref) -> int {
	return int(s.arena[cr + 1])
}


// clause_satisfied reports whether any literal in c is true under assignment,
// which is indexed by variable.
clause_satisfied :: proc(c: Clause, assignment: []bool) -> bool {
	for v in c {
		if lit_is_true(v, assignment) {
			return true
		}
	}
	return false
}


// assign makes l true at the current decision level and records why: the
// Cref of the implying clause in reason, or NO_REASON for decisions and root
// units.
@(private)
assign :: proc(s: ^Solver, l: Literal, reason: Cref) {
	v := lit_var(l)
	when LOKI_LNS_PROFILE {profile_reuse(&s.lns_profile, reason)}
	s.reasons[v] = reason
	s.levels[v] = decision_level(s)
	s.trail_pos[v] = len(s.trail)
	if lit_is_neg(l) {
		s.values[v] = .False
	} else {
		s.values[v] = .True
	}
	append(&s.trail, l)
}

// propagate performs unit propagation on the trail. It returns the Cref of a
// conflicting clause, or NO_REASON if none was found.
@(private)
propagate :: proc(s: ^Solver) -> Cref {
	next_check := s.search_work + PROPAGATE_CHECK
	for s.qhead < len(s.trail) {
		// By work, not by literals: one literal can have a long watch list.
		if s.search_work >= next_check {
			next_check = s.search_work + PROPAGATE_CHECK
			if s.limits_armed && limit_reached(s) {
				return NO_REASON // with qhead short of the trail's end
			}
		}
		p := s.trail[s.qhead]
		s.qhead += 1
		s.propagated += 1
		when LOKI_PROFILE {s.profile_propagated += 1}
		false_lit := lit_not(p)
		s.search_work += 1 + len(s.watches[false_lit])

		// Linear constraints first. Take p's weight off every constraint,
		// Boolean and integer, before checking any: once qhead has passed p,
		// backtrack gives all of p's weights back, even if we return a
		// conflict halfway through.
		if s.has_ints {
			int_count(s, p)
		}
		if s.has_linears {
			s.search_work += 2 * len(s.lin_watches[p])
			for lw in s.lin_watches[p] {
				s.slack[lw.con] -= lw.weight
			}
			for lw in s.lin_watches[p] {
				if confl := linear_check(s, lw.con); confl != NO_REASON {
					return confl
				}
			}
		}
		if s.has_ints {
			if confl := int_propagate(s, p); confl != NO_REASON {
				return confl
			}
			if len(s.max_var_watches) != 0 {
				if confl := max_wake(s, p); confl != NO_REASON {
					return confl
				}
			}
		}

		if len(s.formula.int_all_differents) != 0 {
			if confl := all_diff_wake(s, p); confl != NO_REASON {
				return confl
			}
		}

		ws := &s.watches[false_lit]
		i := 0
		for i < len(ws) {
			w := ws[i]

			bv := lit_value(s, w.blocker)
			if bv == .True {
				i += 1
				continue
			}

			if w.binary {

				c := clause_lits(s, w.cref)
				if c[0] == false_lit {
					c[0], c[1] = c[1], c[0]
				}

				if bv == .False {
					return w.cref
				}

				assign(s, w.blocker, w.cref)
				i += 1
				continue
			}
			cr := w.cref
			c := clause_lits(s, cr)

			// Normalise: Make sure false_lit is in c[1]
			if c[0] == false_lit {
				c[0], c[1] = c[1], c[0]
			}
			// Case 1: other watched lit is True -> Clause Satisfied
			if lit_value(s, c[0]) == .True {
				ws[i].blocker = c[0]
				i += 1
				continue
			}
			// Case 2: Look for replacement watch in c[2], c[3], ...
			found := false
			k := 2
			for k < len(c) {
				if lit_value(s, c[k]) != .False {
					c[1], c[k] = c[k], c[1] // literal goes to watch pos 1
					append(&s.watches[c[1]], Watch{cref = cr, blocker = c[0], binary = false}) // register clause under new watch
					unordered_remove(ws, i) // remove it from old watch list
					found = true
					break
				}
				k += 1
			}
			s.search_work += k
			if found {
				continue
			}
			// Case 3: No replacement, clause stays watching false_lit
			if lit_value(s, c[0]) == .False {
				return cr
			} else {
				ws[i].blocker = c[0]
				assign(s, c[0], cr)
			}
			i += 1
		}
	}

	return NO_REASON
}

// decision_level returns the number of active decisions; 0 is the root level.
@(private)
decision_level :: proc(s: ^Solver) -> int {
	return len(s.level_starts)
}

// new_decision_level starts a new decision level at the current trail length.
// It must be called before assigning the decision literal.
@(private)
new_decision_level :: proc(s: ^Solver) {
	current_trail_len := len(s.trail)
	append(&s.level_starts, current_trail_len)
}


// backtrack returns the solver to the given decision level, unassigning
// everything above it.
@(private)
backtrack :: proc(s: ^Solver, level: int) {
	if level >= decision_level(s) {
		return
	}
	target_trail_length := s.level_starts[level]
	s.search_work += len(s.trail) - target_trail_length
	for len(s.trail) > target_trail_length {
		l := pop(&s.trail)
		// Only entries propagate has passed (before qhead) had their weights taken.
		if s.has_linears && len(s.trail) < s.qhead {
			s.search_work += len(s.lin_watches[l])
			for lw in s.lin_watches[l] {
				s.slack[lw.con] += lw.weight
			}
		}
		if s.has_ints && len(s.trail) < s.qhead {
			for w in s.int_lit_watches[l] {
				s.int_minact[w.con] -= w.coef
			}
		}
		if s.phase_saving {
			s.polarity[lit_var(l)] = !lit_is_neg(l)
		}
		s.values[lit_var(l)] = .Undef
		// Keep the invariant: every unassigned variable is in the heap.
		heap_insert(&s.order, s.activity[:], lit_var(l))
	}
	if s.has_ints {
		int_backtrack(s, target_trail_length)
	}
	if s.has_lp {
		lp_backtrack(s, level)
	}
	resize(&s.level_starts, level)
	s.qhead = target_trail_length
}

// pick_unassigned returns the unassigned variable with the highest activity,
// or false if every variable is assigned. Ties go to the lower-numbered
// variable. Assigned variables left in the heap are discarded as they surface.
@(private)
pick_unassigned :: proc(s: ^Solver) -> (Var, bool) {
	for len(s.order.heap) > 0 {
		v := heap_pop_max(&s.order, s.activity[:])
		if s.values[v] == .Undef {
			return v, true
		}
	}
	return Var(0), false
}

// solve runs conflict-driven clause learning. On .Sat, the satisfying
// assignment is in s.values. Learned clauses go into the solver's arena; the
// formula is left unchanged. solve can be called again on the same solver, and
// keeps what it learned.
solve :: proc(s: ^Solver) -> Result {
	return solve_with_assumptions(s, nil)
}

// lp_decision is the literal to decide for v: its saved phase, or with
// lp_phase, the side of 1/2 the LP's last optimum puts it on, when v has an
// LP column and the last LP solve reached an optimum (CP-SAT's LP-guided
// search; integers always take the LP's value, see int_pick_unfixed). At
// 1/2, or without an LP value, the saved phase decides.
@(private)
lp_decision :: proc(s: ^Solver, v: Var) -> Literal {
	positive := s.polarity[v]
	if (s.lp_phase || s.lp_branch || s.lp_root == .Full_Guided) &&
	   s.has_lp &&
	   s.lp_has_solution &&
	   int(v) < len(s.lp_col_of_var) {
		if col := s.lp_col_of_var[v]; col >= 0 {
			x := s.lp.x[col]
			if x > 0.5 + LP_TOL {
				s.lp_stats.phase_choices += 1
				positive = true
			} else if x < 0.5 - LP_TOL {
				s.lp_stats.phase_choices += 1
				positive = false
			}
		}
	}
	return lit_pos(v) if positive else lit_not(lit_pos(v))
}

// solver_set_phase makes l the value the solver tries first for its variable,
// until phase saving replaces it (CP-SAT's hint for one variable). It first
// returns the solver to level 0, so read any solution before calling it:
// backtracking saves each value it undoes as a phase, and would undo this.
solver_set_phase :: proc(s: ^Solver, l: Literal) {
	backtrack(s, 0)
	s.polarity[lit_var(l)] = !lit_is_neg(l)
}

// solver_set_int_phase makes value the value the solver aims at first for x,
// while x's bounds still allow it. It stays until it's set again; nil clears
// it. x's bound literals [x >= v] get phases to match (true when v <= value),
// the ones made later too, or deciding one of them first would move x off
// value. Like solver_set_phase, it returns the solver to level 0 first.
solver_set_int_phase :: proc(s: ^Solver, x: Int_Var, value: Maybe(int)) {
	backtrack(s, 0)
	s.int_phase[x] = value
	if phase, ok := value.?; ok {
		for vl in s.int_enc[x] {
			s.polarity[lit_var(vl.lit)] = vl.value <= phase
		}
	}
}

// SEARCH_WORK_SECONDS and LP_WORK_SECONDS turn counted work into
// deterministic time: about how long one unit of search_work (a watch entry
// or clause literal visited, a term checked, a reason literal read, a literal
// or sum term undone on backtracking, eight terms scanned for an explanation)
// and one of lp.work (a multiply-add in a dense loop; see LP_SPARSE_WORK for
// the rest) take. Measured on CNF, OPB and integer models; a unit of search
// work took 3 to 15 ns. The LP's was measured against it, so that a unit of
// deterministic time costs the LP about what it costs the search: a dense
// multiply-add took about 0.12 ns where a unit of search work took about 5.
SEARCH_WORK_SECONDS :: 7e-9
LP_WORK_SECONDS :: 1.7e-10

// deterministic_time is the work s has done since it was made, in roughly
// seconds (CP-SAT's deterministic time). Unlike the clock, it is the same on
// every run and every machine, so budgets measured in it don't change the
// search from one run to the next.
deterministic_time :: proc(s: ^Solver) -> f64 {
	return f64(s.search_work) * SEARCH_WORK_SECONDS + f64(s.lp.work) * LP_WORK_SECONDS
}

// solve_with_assumptions is solve, with each literal of assumptions made true
// for this call only. On .Unsat, s.failed_assumptions holds a subset of the
// assumptions that is already Unsat with the formula; if it is empty, the
// formula is Unsat on its own, and every later solve returns .Unsat.
solve_with_assumptions :: proc(s: ^Solver, assumptions: []Literal) -> Result {
	return solve_ordered(s, assumptions, nil)
}

@(private)
solve_ordered :: proc(s: ^Solver, assumptions, order: []Literal) -> Result {
	start := time.tick_now() // the time limit counts the LP's setup too
	clear(&s.failed_assumptions)
	if s.proven_unsat {
		return .Unsat
	}

	backtrack(s, 0)
	s.assumptions = assumptions
	defer s.assumptions = nil
	start_conflicts := s.conflicts
	start_dtime := deterministic_time(s)

	// propagate and the simplex check these too, every PROPAGATE_CHECK units
	// of work or every pivot: one pass can run long (integer bounds that
	// tighten each other a step at a time).
	s.limits_armed = true
	defer s.limits_armed = false
	s.work_end = start_dtime + s.max_deterministic_time if s.max_deterministic_time > 0 else 0
	s.deadline = time.tick_add(start, s.time_limit) if s.time_limit > 0 else {}
	if limit_reached(s) {
		return .Unknown // stopped before it began: don't build the LP
	}
	if !s.lp_ready {
		setup, before := time.tick_now(), deterministic_time(s)
		lp_init(s) // linearization_level is a setting
		s.lp_stats.setup_time = time.tick_since(setup)
		s.lp_stats.setup_work = deterministic_time(s) - before
		s.lp_ready = true
	}

	next_hint := 0
	if len(order) > 0 {s.search_work += 1}
	restart_limit := s.restart_unit
	interval := s.reduce_first
	next_reduce := s.conflicts + s.reduce_first
	conflicts_since_restart := 0

	for {
		// Limits: checked once per propagate, so between any two conflicts.
		if s.max_conflicts > 0 && s.conflicts - start_conflicts >= s.max_conflicts ||
		   s.max_deterministic_time > 0 &&
			   deterministic_time(s) - start_dtime >= s.max_deterministic_time ||
		   s.time_limit > 0 && time.tick_since(start) >= s.time_limit ||
		   s.stop != nil && intrinsics.atomic_load(s.stop) {
			backtrack(s, 0)
			return .Unknown
		}

		when LOKI_PROFILE {t0 := time.tick_now()}
		when LOKI_LNS_PROFILE {prior_work := s.search_work}
		confl := propagate(s)
		when LOKI_LNS_PROFILE {s.lns_profile.propagation += s.search_work - prior_work}
		when LOKI_PROFILE {s.prop_time += time.tick_since(t0)}
		if confl == NO_REASON && s.qhead < len(s.trail) {
			continue // propagate stopped at a limit: the check above ends the search
		}

		// Only the assumptions are on the trail here. A lower bound
		// under the improvement cutoff also bounds the optimum up to
		// the saved incumbent. Never include a free branch or LNS holds.
		if s.ranked_lb != nil && confl == NO_REASON && decision_level(s) == len(s.assumptions) {
			s.ranked_lb^ = max(s.ranked_lb^, s.int_lb[s.lp_objective])
		}
		// At a fixpoint, the LP gets a look before the next decision. What it
		// assigns needs propagating, so go round again.
		// Not while assumptions are still being placed, one level each: an
		// LNS try holds thousands, and the LP would run at every one.
		// Nor once propagation has used up the limits: the LP is optional work.
		if confl == NO_REASON &&
		   s.has_lp &&
		   decision_level(s) >= len(s.assumptions) &&
		   !limit_reached(s) {
			confl = lp_propagate(s)
			if confl == NO_REASON && s.qhead < len(s.trail) {
				continue
			}
		}

		switch confl {
		case NO_REASON:
			if s.conflicts >= next_reduce {
				reduce_db(s)
				interval += s.reduce_inc
				next_reduce += interval
			}
			if conflicts_since_restart >= restart_limit {
				backtrack(s, 0)
				conflicts_since_restart = 0
				s.restarts += 1
				switch s.restart_schedule {
				case .Geometric:
					restart_limit = restart_limit * 3 / 2
				case .Luby:
					restart_limit = s.restart_unit * luby(s.restarts + 1)
				}
				continue
			}
			// Assumptions first: assumption i is decided at level i + 1.
			decision: Literal
			assumed := false
			for decision_level(s) < len(s.assumptions) {
				a := s.assumptions[decision_level(s)]
				switch lit_value(s, a) {
				case .True:
					new_decision_level(s)
					continue
				case .False:
					analyze_final(s, a)
					return .Unsat
				case .Undef:
					decision = a
					assumed = true
				}
				break
			}
			if !assumed {
				when LOKI_LNS_PROFILE {profile_domains(s)}
				when LOKI_PROFILE {t1 := time.tick_now()}
				v: Var
				ok := false
				// Give control back to conflict-driven search on the first
				// conflict. Backjumps and restarts never replay the prefix.
				if next_hint < len(order) && s.conflicts == start_conflicts {
					v, ok = pick_hint(s, order, &next_hint)
					if limit_reached(s) {continue}
				}
				if !ok && s.lp_branch && s.lp_has_solution {
					v, ok = lp_branch_pick(s)
					if limit_reached(s) {continue}
				}
				if !ok {v, ok = pick_unassigned(s)}
				when LOKI_PROFILE {s.pick_time += time.tick_since(t1)}
				prior := s.lp_stats.phase_choices
				if ok {
					decision = lp_decision(s, v)
				} else {
					// Every Boolean is set: fix the integers still open.
					decision, ok = int_pick_unfixed(s)
					if !ok {
						return .Sat
					}
				}
				if t := s.initial_trace; t != nil && t.on_initial_decision != nil {
					t.on_initial_decision(
						t.data,
						decision,
						s.polarity[lit_var(decision)],
						s.lp_stats.phase_choices != prior,
					)
				}
				s.decisions += 1
			}
			new_decision_level(s)
			when LOKI_LNS_PROFILE {s.lns_profile.trace =
					s.lns_profile.trace * 1099511628211 + u64(decision) + 1}
			assign(s, decision, NO_REASON)

		case:
			if s.lp_branch {s.lp_refresh = true}
			if confl == LP_CONFLICT {
				lp_conflict_backjump(s)
			}
			if decision_level(s) == 0 {
				s.proven_unsat = true
				return .Unsat
			}
			when LOKI_PROFILE {t2 := time.tick_now()}
			learnt, backjump_level := analyze(s, confl)
			when LOKI_PROFILE {s.analyze_time += time.tick_since(t2)}
			s.var_inc /= 0.95
			s.conflicts += 1
			conflicts_since_restart += 1
			lbd := compute_lbd(s, learnt[:])
			backtrack(s, backjump_level)
			if len(learnt) == 1 {
				assign(s, learnt[0], NO_REASON)
			} else {
				cr := clause_alloc(s, learnt[:], learned = true, lbd = lbd)
				when LOKI_LNS_PROFILE {
					if s.lns_profile.current !=
					   nil {s.lns_profile.origin[cr] = len(s.lns_profile.interrupted)}
				}
				append(&s.learnts, cr)
				attach(s, cr)
				assign(s, learnt[0], cr)
			}
		}
	}
}

// analyze performs conflict analysis on the conflict clause `confl` using the
// first Unique Implication Point (1UIP) scheme. It walks the implication graph
// backwards from the conflict, resolving the reason clauses of trail literals
// until only one literal from the current decision level remains (the UIP).
//
// Returns the learnt clause and the level to backjump to:
//   clause   - slot 0 holds the negated UIP literal, which the clause asserts
//              after backjumping; slots 1.. hold falsified literals from
//              earlier decision levels, with the highest-level one swapped
//              into slot 1 so the two watched literals are the asserting one
//              and the latest-level one.
//   backjump_level - highest decision level among clause[1:], or 0 for a unit clause.
//
// The clause is then minimized according to s.minimize (see Minimize_Mode), and
// its length before and after minimizing is added to s.max_literals and
// s.tot_literals.
//
// As a side effect, every newly seen variable above decision level 0 is bumped
// (VSIDS), so variables involved in recent conflicts are preferred by
// pick_unassigned.
//
// clause is a view of s.learnt_buffer: valid until the next analyze, and the
// caller must not delete it.
@(private)
analyze :: proc(s: ^Solver, confl: Cref) -> (clause: []Literal, backjump_level: int) {
	learnt := &s.learnt_buffer
	clear(learnt)
	append(learnt, Literal(0)) // reserves slot 0 for the negated UIP

	counter := 0 // seen literals at the current level still to resolve
	p: Literal
	p_set := false
	idx := len(s.trail) - 1
	confl := confl // mutable copy of the parameter
	current := decision_level(s)

	// each time around the loop, look at one clause.
	// first the conflict clause, then the reason clauses.
	for {
		c := reason_lits(s, lit_var(p)) if p_set else conflict_lits(s, confl)
		when LOKI_PROFILE {
			if p_set {
				s.profile_reasons += 1
				s.profile_reason_lits += len(c)
				s.profile_max_reason = max(s.profile_max_reason, len(c))
			}
		}
		s.search_work += len(c)
		// skip c[0] once resolving reasons: it is p itself, the literal this
		// clause propagated. the conflict clause asserts nothing, so the
		// first pass scans every literal.
		start := 1 if p_set else 0

		for k in start ..< len(c) {
			q := c[k]
			v := lit_var(q)

			// ignore duplicates and level-0 facts (permanent assignments)
			if !s.seen[v] && s.levels[v] > 0 {
				s.seen[v] = true
				bump(s, v)
				if s.levels[v] == current {
					counter += 1
				} else {
					append(learnt, q)
				}
			}
		}

		// reverse trail order is reverse implication order
		for !s.seen[lit_var(s.trail[idx])] {
			idx -= 1
		}
		p = s.trail[idx]
		p_set = true
		idx -= 1
		s.seen[lit_var(p)] = false
		counter -= 1

		if counter == 0 {
			break // p is the 1UIP
		}
		// next time around, expand p's reason
	}

	// after backjumping, all other learnt literals are still false, so the
	// clause propagates lit_not(p)
	learnt[0] = lit_not(p)
	clear(&s.seen_to_clear)
	append(&s.seen_to_clear, ..learnt[1:])
	s.max_literals += len(learnt)
	switch s.minimize {
	case .None:
	// Nothing: keep the clause as it is
	case .Local:
		j := 1
		for i in 1 ..< len(learnt) {
			v := lit_var(learnt[i])
			keep := s.reasons[v] == NO_REASON
			if !keep {
				c := reason_lits(s, v)
				for k in 1 ..< len(c) {
					u := lit_var(c[k])
					if !s.seen[u] && s.levels[u] > 0 {
						keep = true
						break
					}
				}
			}
			if keep {
				learnt[j] = learnt[i]
				j += 1
			}
		}
		resize(learnt, j)
	case .Recursive:
		levels: u32
		for i in 1 ..< len(learnt) {
			levels |= abstract_level(s, lit_var(learnt[i]))
		}
		j := 1
		for i in 1 ..< len(learnt) {
			v := lit_var(learnt[i])
			keep := s.reasons[v] == NO_REASON || !lit_redundant(s, learnt[i], levels)
			if keep {
				learnt[j] = learnt[i]
				j += 1
			}
		}
		resize(learnt, j)
	}


	s.tot_literals += len(learnt)

	// backjump level = highest level among learnt[1:], move that literal into slot 1
	max_i := 1
	for i in 1 ..< len(learnt) {
		lvl := s.levels[lit_var(learnt[i])]
		if lvl > backjump_level {
			backjump_level = lvl
			max_i = i
		}
	}
	if len(learnt) > 1 {
		learnt[1], learnt[max_i] = learnt[max_i], learnt[1]
	}

	// clear seen for older level literals. current level literals were already cleared
	for l in s.seen_to_clear {
		s.seen[lit_var(l)] = false
	}

	return learnt[:], backjump_level
}

// analyze_final fills s.failed_assumptions when assumption a is found false:
// a, plus every assumption that a's falsification depends on. It walks the trail
// back like analyze, following every reason to the decisions, which are all
// assumptions here, and stops at level 0.
@(private)
analyze_final :: proc(s: ^Solver, a: Literal) {
	append(&s.failed_assumptions, a)
	if decision_level(s) == 0 {
		return
	}

	s.seen[lit_var(a)] = true
	#reverse for l in s.trail[s.level_starts[0]:] {
		x := lit_var(l)
		if !s.seen[x] {
			continue
		}
		if s.reasons[x] == NO_REASON {
			// a decision above level 0 is an assumption: blame it
			append(&s.failed_assumptions, l)
		} else {
			// propagated: follow its reason, as analyze does
			for q in reason_lits(s, x)[1:] {
				if s.levels[lit_var(q)] > 0 {
					s.seen[lit_var(q)] = true
				}
			}
		}
		s.seen[x] = false
	}
	// a's variable is never reached if a became false at level 0
	s.seen[lit_var(a)] = false
}

// bump adds var_inc to activity[v]; if the result exceeds 1e100, it rescales
// all activities and var_inc by 1e-100 to avoid overflow.
@(private)
bump :: proc(s: ^Solver, v: Var) {
	s.activity[v] += s.var_inc
	heap_increase(&s.order, s.activity[:], v)
	if s.activity[v] > 1e100 {
		// rescale activity and var_inc by 1e-100
		for &a in s.activity {
			a *= 1e-100
		}
		s.var_inc *= 1e-100
	}
}

// compute_lbd returns the number of distinct decision levels among lits.
@(private)
compute_lbd :: proc(s: ^Solver, lits: []Literal) -> int {
	lbd := 0
	for l in lits {
		v := lit_var(l)
		lvl := s.levels[v]

		if !s.lbd_levels[lvl] {
			s.lbd_levels[lvl] = true
			lbd += 1
		}
	}

	for l in lits {
		v := lit_var(l)
		lvl := s.levels[v]
		s.lbd_levels[lvl] = false
	}

	return lbd
}

// locked reports whether clause cr is the reason for a literal that is assigned
// now. Deleting a locked clause would leave analyze following reasons[v] to a
// clause that no longer exists. A clause only ever implies its c[0], and
// backtrack leaves stale reasons behind, so both halves of the test are needed.
@(private)
locked :: proc(s: ^Solver, cr: Cref) -> bool {
	c := clause_lits(s, cr)

	return lit_value(s, c[0]) == .True && s.reasons[lit_var(c[0])] == cr
}

// collect_victims returns the Crefs of the learned clauses to delete: of those
// in s.learnts with LBD > 2 (glue clauses are kept) that are not locked, the
// worse half by LBD. The caller owns the returned array and frees it with delete.
@(private)
collect_victims :: proc(s: ^Solver) -> [dynamic]Cref {
	candidates: [dynamic]Victim_Candidate
	defer delete(candidates)

	result: [dynamic]Cref

	for cr in s.learnts {
		lbd := clause_lbd(s, cr)
		// learned clauses with LBD > 2 that aren't locked, each paired with its LBD
		if lbd > 2 && !locked(s, cr) {
			append(&candidates, Victim_Candidate{cr = cr, lbd = lbd})
		}
	}

	// sort it worst-first (highest LBD first)
	slice.sort_by(candidates[:], proc(a, b: Victim_Candidate) -> bool {
		return a.lbd > b.lbd
	})

	// declare victims
	// loop over first half of candidates: append each one's cr to victims
	for k in 0 ..< len(candidates) / 2 {
		append(&result, candidates[k].cr)
	}

	return result
}

@(private)
reduce_db :: proc(s: ^Solver) {
	victims := collect_victims(s)
	defer delete(victims)
	for cr in victims {
		s.arena[cr] |= DELETED_BIT
		s.wasted += HEADER_WORDS + len(clause_lits(s, cr))
	}

	// Drop watches of deleted clauses.
	for &ws in s.watches {
		j := 0
		for w in ws {
			if !clause_deleted(s, w.cref) {
				ws[j] = w
				j += 1
			}
		}
		resize(&ws, j)
	}

	// Drop deleted clauses from learnts, so the next reduce_db never picks them again.
	j := 0
	for cr in s.learnts {
		if !clause_deleted(s, cr) {
			s.learnts[j] = cr
			j += 1
		}
	}
	resize(&s.learnts, j)

	s.clauses_deleted += len(victims)
	s.reductions += 1
	if f64(s.wasted) > COMPACT_FRAC * f64(len(s.arena)) {
		arena_compact(s)
	}
}

// arena_compact copies the live clauses, in order, into a new arena, and
// moves every Cref the solver holds (watches, reasons of assigned variables,
// learnts) to its clause's new position. reduce_db calls it once wasted words
// pass COMPACT_FRAC of the arena. Any slice from clause_lits is invalid
// afterwards, so it must not run while propagate or analyze holds one.
@(private)
arena_compact :: proc(s: ^Solver) {
	// Part 1 - copy
	to := make([dynamic]u32, 0, len(s.arena) - s.wasted, s.allocator)
	pos := 0
	for pos < len(s.arena) {
		header := s.arena[pos]
		words := HEADER_WORDS + int(header & SIZE_MASK)

		if header & DELETED_BIT == 0 {
			new_cr := u32(len(to))
			append(&to, ..s.arena[pos:pos + words])
			s.arena[pos] = header | RELOCATED_BIT
			s.arena[pos + 1] = new_cr
		}

		pos += words
	}

	// Part 2 - relocate
	relocate :: proc(old: []u32, cr: Cref) -> Cref {
		assert(old[cr] & RELOCATED_BIT != 0, "a Cref to a deleted clause")
		return Cref(old[int(cr) + 1])
	}
	for &ws in s.watches {
		for &w in ws {
			w.cref = relocate(s.arena[:], w.cref)
		}
	}

	for l in s.trail {
		v := lit_var(l)
		if s.reasons[v] != NO_REASON && s.reasons[v] & LINEAR_BIT == 0 {
			s.reasons[v] = relocate(s.arena[:], s.reasons[v])
		}
	}

	for &cr in s.learnts {
		cr = relocate(s.arena[:], cr)
	}
	when LOKI_LNS_PROFILE {
		live: map[Cref]int
		for cr, id in s.lns_profile.origin {
			if s.arena[cr] & RELOCATED_BIT != 0 {live[relocate(s.arena[:], cr)] = id}
		}
		delete(s.lns_profile.origin)
		s.lns_profile.origin = live
	}
	// Part 3 - swap
	delete(s.arena)
	s.arena = to
	s.wasted = 0
}

@(private)
luby :: proc(i: int) -> int {
	n := i
	for {
		size := 1

		for size < n {
			size = 2 * size + 1
		}
		if n == size {
			return (size + 1) / 2
		}
		n -= (size - 1) / 2
	}
}

@(private)
abstract_level :: proc(s: ^Solver, v: Var) -> u32 {
	return u32(1) << uint(s.levels[v] & 31)
}

@(private)
lit_redundant :: proc(s: ^Solver, p: Literal, abstract_levels: u32) -> bool {
	clear(&s.analyze_stack)
	append(&s.analyze_stack, p)

	top := len(s.seen_to_clear)
	for len(s.analyze_stack) > 0 {
		q := pop(&s.analyze_stack)
		c := reason_lits(s, lit_var(q))
		for l in c[1:] {
			v := lit_var(l)
			if s.seen[v] || s.levels[v] == 0 {
				continue
			}
			if s.reasons[v] != NO_REASON && abstract_level(s, v) & abstract_levels != 0 {
				s.seen[v] = true
				append(&s.analyze_stack, l)
				append(&s.seen_to_clear, l)
			} else {
				for i in top ..< len(s.seen_to_clear) {
					s.seen[lit_var(s.seen_to_clear[i])] = false
				}
				resize(&s.seen_to_clear, top)
				return false
			}
		}
	}

	return true
}

// learned_lbd_stats returns the average LBD of the learned clauses the solver
// still holds, and how many of them are glue clauses (LBD <= 2). With no
// learned clauses, the average is 0.
learned_lbd_stats :: proc(s: ^Solver) -> (avg_lbd: f64, glue: int) {
	sum := 0
	for cr in s.learnts {
		lbd := clause_lbd(s, cr)
		sum += lbd
		if lbd <= 2 {
			glue += 1
		}
	}

	if len(s.learnts) > 0 {
		avg_lbd = f64(sum) / f64(len(s.learnts))
	}
	return avg_lbd, glue
}

// Enforcement is how far a constraint's enforcement literals are from
// switching it on.
@(private)
Enforcement :: enum {
	On,
	Off,
	Last_Open,
	Open,
}

// enforcement_status reports the Enforcement of lits under s's current
// assignment, and for .Last_Open, the one unassigned literal.
@(private)
enforcement_status :: proc(s: ^Solver, lits: []Literal) -> (status: Enforcement, open: Literal) {
	status, open = .On, NO_LITERAL
	for e in lits {
		switch lit_value(s, e) {
		case .False:
			return .Off, NO_LITERAL
		case .True: // still on, keep looking
		case .Undef:
			if status == .On {
				status = .Last_Open
				open = e
			} else {
				status = .Open
			}
		}
	}
	return status, open
}

// linear_check propagates constraint con from its current slack and returns
// the conflict, or NO_REASON. Only a constraint that is on can conflict or
// force its terms. One that is on except for one open enforcement literal, and
// is already over k, forces that literal false.
@(private)
linear_check :: proc(s: ^Solver, con: u32) -> Cref {
	c := &s.formula.linears[con]
	slack := s.slack[con]
	status, open := enforcement_status(s, c.enforcement)
	switch status {
	case .Off, .Open:
		return NO_REASON
	case .Last_Open:
		if slack < 0 {
			assign(s, lit_not(open), Cref(con) | LINEAR_BIT)
		}
		return NO_REASON
	case .On:
	}
	if slack < 0 {
		return Cref(con) | LINEAR_BIT
	}
	checked := 0
	for w, i in c.weights {
		if w <= slack {
			break // largest first: every later weight fits too
		}
		checked += 1
		if lit_value(s, c.lits[i]) == .Undef {
			assign(s, lit_not(c.lits[i]), Cref(con) | LINEAR_BIT)
		}
	}
	s.search_work += checked
	return NO_REASON
}

// reason_lits returns the reason of assigned variable v as a clause: v's true
// literal first, then false literals assigned before it. A linear or integer
// reason is built on the spot in s.explain_buffer, and a chain reason in
// s.chain_buffer; each is valid until the next one.
@(private)
reason_lits :: proc(s: ^Solver, v: Var) -> []Literal {
	r := s.reasons[v]
	if r & LINEAR_BIT == 0 {
		return clause_lits(s, r)
	}
	pos := s.trail_pos[v]
	if r == ALL_DIFF_REASON {
		return s.all_diff_reasons[v]
	}
	if r == MAX_REASON {
		return max_explain(s, s.max_reasons[v], s.trail[pos], pos)
	}
	if r == CHAIN_REASON {
		s.chain_buffer = {s.trail[pos], lit_not(s.chain_from[v])}
		return s.chain_buffer[:]
	}
	if r & INT_BIT != 0 {
		return int_linear_explain(s, u32(r &~ (LINEAR_BIT | INT_BIT)), s.trail[pos], pos)
	}
	return linear_explain(s, u32(r &~ LINEAR_BIT), s.trail[pos], pos)
}

// conflict_lits returns conflict confl as a clause with every literal false.
// A linear or integer conflict is built in s.explain_buffer, as in
// reason_lits, and a pair conflict is s.pair_conflict.
@(private)
conflict_lits :: proc(s: ^Solver, confl: Cref) -> []Literal {
	if confl & LINEAR_BIT == 0 {
		return clause_lits(s, confl)
	}
	if confl == ALL_DIFF_REASON {
		return s.all_diff_conflict
	}
	if confl == MAX_REASON {
		return max_explain(s, s.max_conflict, NO_LITERAL, s.qhead)
	}
	if confl == PAIR_CONFLICT {
		return s.pair_conflict[:]
	}
	if confl == LP_CONFLICT {
		return s.lp_conflict[:]
	}
	if confl & INT_BIT != 0 {
		return int_linear_explain(s, u32(confl &~ (LINEAR_BIT | INT_BIT)), NO_LITERAL, s.qhead)
	}
	return linear_explain(s, u32(confl &~ LINEAR_BIT), NO_LITERAL, s.qhead)
}

// NO_LITERAL is linear_explain's "no head": a conflict asserts nothing.
@(private)
NO_LITERAL :: Literal(max(u32))

// linear_explain builds the clause that explains constraint con: head first
// (unless it is NO_LITERAL), then ¬e for every true enforcement literal e, then
// ¬t for every true term t that sits on the trail before position before. Those
// switch the constraint on, and the terms alone already use up too much of k,
// so the clause follows from the constraint.
@(private)
linear_explain :: proc(s: ^Solver, con: u32, head: Literal, before: int) -> []Literal {
	when LOKI_PROFILE {start := time.tick_now()}
	defer when LOKI_PROFILE {s.profile_linear_time += time.tick_since(start)}
	buf := &s.explain_buffer
	clear(buf)

	if head != NO_LITERAL {
		append(buf, head)
	}

	c := &s.formula.linears[con]
	s.search_work += (len(c.lits) + len(c.enforcement) + 7) / 8 // a quick scan: an eighth each
	// Every true enforcement literal was true before anything the constraint
	// did, so these need no trail cutoff. (A literal forced false by
	// .Last_Open is the head, and false, so it's skipped here.)
	for e in c.enforcement {
		if lit_value(s, e) == .True {
			append(buf, lit_not(e))
		}
	}
	for l in c.lits {
		if lit_value(s, l) == .True && s.trail_pos[lit_var(l)] < before {
			append(buf, lit_not(l))
		}
	}

	when LOKI_CHECK {
		ensure(
			explanation_implied(c^, buf[:]),
			"loki: internal error: a linear explanation doesn't follow from its constraint",
		)
	}

	return buf[:]
}

// LOKI_CHECK checks every linear explanation as it's built (see
// explanation_implied). It's on in test builds and off otherwise; build with
// -define:LOKI_CHECK=true to turn it on anywhere.
LOKI_CHECK :: #config(LOKI_CHECK, ODIN_TEST)

// explanation_implied reports whether clause follows from c, looking at the
// clause alone: with every literal of clause false, can c still hold? It can if
// some enforcement literal isn't forced true (c may be off), or if the terms
// forced true add up to at most k (every other term can be false). Otherwise
// every assignment that breaks clause breaks c, so c implies clause.
@(private)
explanation_implied :: proc(c: Linear, clause: []Literal) -> bool {
	for e in c.enforcement {
		if !slice.contains(clause, lit_not(e)) {
			return false
		}
	}
	sum := 0
	for l, i in c.lits {
		if slice.contains(clause, lit_not(l)) {
			sum += c.weights[i]
		}
	}

	return sum > c.k
}
