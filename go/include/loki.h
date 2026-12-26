/* loki.h: the C API of loki, a constraint solver written in Odin.
 *
 * Build libloki.so with scripts/test_c.sh, then compile with -Iinclude and
 * link with -lloki.
 *
 * Literals are DIMACS-style: variable 1 is 1 and its negation is -1. 0 is
 * never a literal. Integer variables are numbered separately, from 0.
 *
 * Every function checks its arguments. On a bad argument it returns one of
 * the negative LOKI_ERR_* codes and changes nothing. What can't be checked:
 * a pointer to a model that was already freed, or a lits array shorter than
 * the n passed with it. loki_last_error(m) says what went wrong.
 *
 * One model must not be used by two threads at the same time. Separate
 * models on separate threads are fine.
 */

#ifndef LOKI_H
#define LOKI_H

#include <stdbool.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Solve results (the same numbers as IPASIR and SAT competition exit
 * codes). */
#define LOKI_UNKNOWN 0 /* no answer */
#define LOKI_SAT 10    /* a solution was found: read it with loki_value */
#define LOKI_UNSAT 20  /* no solution exists */

/* Status codes. Every error is negative, so functions that return a
 * variable (>= 1) or a value (0 or 1) return errors the same way. */
#define LOKI_OK 0
#define LOKI_ERR_NULL (-1)        /* a pointer argument was NULL */
#define LOKI_ERR_LITERAL (-2)     /* 0, or a variable the model doesn't have */
#define LOKI_ERR_COUNT (-3)       /* a negative length */
#define LOKI_ERR_NO_SOLUTION (-4) /* no LOKI_SAT solve since the last change */
#define LOKI_ERR_LIMIT (-5)       /* no more variables fit in an int32_t */
#define LOKI_ERR_INT_VAR (-6)     /* an integer variable the model doesn't have */
#define LOKI_ERR_ARGUMENT (-7)    /* a bad value: an op that isn't LE/GE/EQ, lo > hi,
                                   * bad options, a rule out of place */
#define LOKI_ERR_OVERFLOW (-8)    /* numbers too large: see LOKI_SUM_LIMIT */

/* Comparisons for the sums. 0 is not one, so a forgotten op is an error. */
#define LOKI_LE 1 /* at most k */
#define LOKI_GE 2 /* at least k */
#define LOKI_EQ 3 /* exactly k */

/* The largest number loki's sums work with: the absolute values of a sum's
 * weights (for integers, each coefficient times its variable's range) plus
 * abs(k) must add up to at most this, and so must every value of an integer
 * variable. Objectives may span a quarter of it. */
#define LOKI_SUM_LIMIT INT64_C(4611686018427387903)

/* A model: variables, constraints and the last solution. Opaque: only
 * loki's functions look inside. */
typedef struct loki_model loki_model;

/* A new, empty model. Free it with loki_model_free, never with free(). */
loki_model *loki_model_new(void);

/* Frees m, its constraints and its last solution. NULL does nothing. */
void loki_model_free(loki_model *m);

/* The message of the last call on m, or "" if it succeeded. The string
 * belongs to m: it changes with m's next call and goes away with
 * loki_model_free. For a NULL m, a fixed message. */
const char *loki_last_error(loki_model *m);

/* Adds a Boolean variable and returns its number: 1 for the first, then
 * 2, 3, ... The number is also its positive literal; minus it is the
 * negation. Errors: LOKI_ERR_NULL, LOKI_ERR_LIMIT. Drops the last
 * solution. */
int32_t loki_new_bool(loki_model *m);

/* Adds "at least one of lits[0..n-1] is true" and returns LOKI_OK.
 * loki copies the literals, so the array may be reused at once.
 * n == 0 adds the empty clause, which no solution satisfies (lits may then
 * be NULL). Errors: LOKI_ERR_NULL (m, or lits with n > 0),
 * LOKI_ERR_COUNT (n < 0), LOKI_ERR_LITERAL (any bad literal; nothing is
 * added). Drops the last solution. */
int32_t loki_add_clause(loki_model *m, const int32_t *lits, int32_t n);

/* Adds "at most one of lits[0..n-1] is true". Arguments, errors and
 * copying as for loki_add_clause. Drops the last solution. */
int32_t loki_add_at_most_one(loki_model *m, const int32_t *lits, int32_t n);

/* Adds "exactly one of lits[0..n-1] is true"; with n == 0 it can never
 * hold. Arguments, errors and copying as for loki_add_clause. Drops the
 * last solution. */
int32_t loki_add_exactly_one(loki_model *m, const int32_t *lits, int32_t n);

/* Adds "the sum of weights[i] over the true lits[i] (op) k" and returns
 * LOKI_OK. op is LOKI_LE, LOKI_GE or LOKI_EQ. weights may be NULL, meaning
 * 1 each. Errors: those of loki_add_clause, LOKI_ERR_ARGUMENT (op),
 * LOKI_ERR_OVERFLOW (abs(k) plus every abs(weight) past LOKI_SUM_LIMIT).
 * Nothing is added on an error. Drops the last solution. */
int32_t loki_add_linear(loki_model *m, const int32_t *lits, const int64_t *weights, int32_t n,
                        int32_t op, int64_t k);

/* Adds an integer variable that takes one value from lo to hi, and returns
 * its number: 0, 1, 2, ... Errors: LOKI_ERR_NULL, LOKI_ERR_ARGUMENT
 * (lo > hi), LOKI_ERR_OVERFLOW (outside -LOKI_SUM_LIMIT..LOKI_SUM_LIMIT),
 * LOKI_ERR_LIMIT. Drops the last solution. */
int32_t loki_new_int(loki_model *m, int64_t lo, int64_t hi);

/* Write a literal to *lit and return LOKI_OK: [x >= v], [x <= v], or one
 * that is true exactly when x == v. Use it like any literal: in clauses,
 * sums, objectives, loki_value. Errors: LOKI_ERR_NULL (m or lit),
 * LOKI_ERR_INT_VAR, LOKI_ERR_LIMIT. They may add variables, so they drop
 * the last solution. */
int32_t loki_int_ge(loki_model *m, int32_t x, int64_t v, int32_t *lit);
int32_t loki_int_le(loki_model *m, int32_t x, int64_t v, int32_t *lit);
int32_t loki_int_eq(loki_model *m, int32_t x, int64_t v, int32_t *lit);

/* Adds "the sum of coefs[i] * vars[i] (op) k" and returns LOKI_OK. coefs
 * may be NULL, meaning 1 each. Errors: LOKI_ERR_NULL (m, or vars with
 * n > 0), LOKI_ERR_COUNT, LOKI_ERR_INT_VAR, LOKI_ERR_ARGUMENT (op),
 * LOKI_ERR_OVERFLOW. Nothing is added on an error. Drops the last
 * solution. */
int32_t loki_add_int_linear(loki_model *m, const int32_t *vars, const int64_t *coefs, int32_t n,
                            int32_t op, int64_t k);

/* The following four constraints return LOKI_OK and drop the last solution
 * on success. On error the model and its last solution are unchanged.
 * Inside a rule each constraint holds only while the rule is in force.
 * Arrays are read only during the call.
 *
 * Max and min set target to the largest or smallest of vars, respectively.
 * Errors: LOKI_ERR_NULL (m, or vars with n > 0), LOKI_ERR_COUNT (n < 0),
 * LOKI_ERR_ARGUMENT (n == 0), LOKI_ERR_INT_VAR, LOKI_ERR_OVERFLOW,
 * LOKI_ERR_LIMIT if the encoding needs more Boolean variables. */
int32_t loki_add_max_equality(loki_model *m, int32_t target, const int32_t *vars, int32_t n);
int32_t loki_add_min_equality(loki_model *m, int32_t target, const int32_t *vars, int32_t n);

/* Sets target to the absolute value of x. Errors: LOKI_ERR_NULL (m),
 * LOKI_ERR_INT_VAR, LOKI_ERR_OVERFLOW, LOKI_ERR_LIMIT if the encoding
 * needs another Boolean variable. */
int32_t loki_add_abs_equality(loki_model *m, int32_t target, int32_t x);

/* Require pairwise distinct values. Intended for small finite domains,
 * since the encoding enumerates them. Repeating a variable is infeasible. */
int32_t loki_add_all_different(loki_model *m, const int32_t *vars, int32_t n);

typedef struct loki_transition {
  int32_t from;
  int64_t value;
  int32_t to;
} loki_transition;

/* Require a path from start to any accepting state consuming vars in order.
 * States are numbered 0 through state_count - 1. Multiple paths are allowed.
 * An empty sequence accepts exactly when start is accepting.
 * Both constraints honor rules and borrow arrays only during the call.
 * NULL is allowed for empty arrays. Errors include LOKI_ERR_NULL, _COUNT,
 * _INT_VAR, _ARGUMENT (invalid state) and _LIMIT (encoding too large). */
int32_t loki_add_automaton(loki_model *m, const int32_t *vars, int32_t n,
                           int32_t state_count, int32_t start,
                           const int32_t *accepting, int32_t n_accepting,
                           const loki_transition *transitions, int32_t n_transitions);

/* Compares the sum of weights over true lits plus coefs[i] * vars[i] with
 * k using LOKI_LE, LOKI_GE or LOKI_EQ. A NULL weights or coefs means 1 each.
 * Otherwise weights contains n_lits entries and coefs contains n_vars.
 * Either term count may be zero. Errors: LOKI_ERR_NULL (m or a term array
 * with a positive count), LOKI_ERR_COUNT, LOKI_ERR_LITERAL,
 * LOKI_ERR_INT_VAR, LOKI_ERR_ARGUMENT (op), LOKI_ERR_OVERFLOW. */
int32_t loki_add_mixed_linear(loki_model *m, const int32_t *lits, const int64_t *weights,
                             int32_t n_lits, const int32_t *vars, const int64_t *coefs,
                             int32_t n_vars, int32_t op, int64_t k);

/* A stop flag: set it from any thread to stop a solve that runs with it in
 * its options. Opaque. */
typedef struct loki_stop loki_stop;

/* A new stop flag, not yet set, or NULL if out of memory. Free it with
 * loki_stop_free. One flag may serve any number of solves, but once set it
 * stays set: a new solve needs a new flag. */
loki_stop *loki_stop_new(void);

/* Sets s: a solve running with s stops soon after, and one that starts with
 * s later stops at once. Safe to call from any thread at any time while s
 * exists. NULL does nothing. */
void loki_stop_request(loki_stop *s);

/* Frees s. No solve may still be running with it. NULL does nothing. */
void loki_stop_free(loki_stop *s);

/* Opt-in repair of a feasible roster. Shift and worker IDs are zero-based.
 * Give n shifts sorted by start hour, with end > start and 0/1 flags.
 * Each shift has one owner. Each limits vector is in the order hours,
 * shifts, nights, weekends. Inclusive bounds must include the incumbent.
 * Optional signed selection prices use 360360 units per preference point. */
typedef struct {
  int32_t start, end, night, weekend;
} loki_shift;
typedef struct {
  int32_t lo[4], hi[4], price[4];
} loki_worker_limits;
typedef struct {
  uint64_t seed;
  int64_t time_ns, repair_ns;
  int32_t rounds, per_worker, weekly, rest;
} loki_roster_options;
typedef struct {
  int64_t score, upper_bound, gain, rounds, screened, recovered, solves, proven, improvements;
  int64_t last_bound, stopped;
} loki_roster_report;

/* points[n][people] in row-major order, -1 unavailable, 0..3 eligible.
 * owners[n] is updated on success. Optional reference[n] breaks ties by
 * retaining owners. Provide at least two workers. An empty team selects
 * automatically, otherwise give 2..4 distinct workers. An empty release
 * selects up to per_worker (1..8) shifts each. Explicit released IDs must
 * be sorted, distinct, owned by team, count <= 32, with rounds = 1.
 * weekly counts starts per 168 hours from hour zero. rest is minimum hours
 * between shifts. Set positive rounds, weekly and repair_ns (solver cap).
 * time_ns is an optional overall wall budget, zero for none. proven counts
 * local primary proofs. last_bound bounds the gain of the last release
 * relative to its own start. upper_bound bounds the global preference
 * score, so equality with score certifies preference optimality.
 * Returns LOKI_OK or LOKI_ERR_NULL, LOKI_ERR_COUNT or LOKI_ERR_ARGUMENT.
 * On error owners and report are unchanged. No buffers are retained. */
int32_t loki_roster_repair(const loki_shift *shifts, int32_t n, const loki_worker_limits *limits,
                           int32_t people, const int8_t *points, int32_t *owners,
                           const int32_t *reference, const int32_t *team, int32_t size,
                           const int32_t *released, int32_t count, const loki_roster_options *opts,
                           loki_stop *stop, loki_roster_report *report);

/* Profiles for loki_options.profile. */
#define LOKI_PROFILE_DEFAULT 0
/* presolve, level-2 linearization, a full root LP, LP-guided decisions and
 * exact repair of one-slot gaps: the CLI's --opt-profile coverage. */
#define LOKI_PROFILE_COVERAGE 1
/* Presolve and a full root LP. Pair with LOKI_INITIAL_RELAXATION for
 * the ranked scheduling configuration. */
#define LOKI_PROFILE_FULL_ROOT 2
/* Short adaptive neighborhoods on the final priority. One goal uses
 * selective initial search. Multiple goals use presolve, a full root LP,
 * relaxation guidance and a wider choice of replacements. An explicit
 * nonzero initial_search overrides only the initial guidance. */
#define LOKI_PROFILE_ADAPTIVE 3
/* Adaptive search with stronger LP bounds for unequal Boolean weights
 * and ranked objectives. */
#define LOKI_PROFILE_BOUNDS 4
/* Bounds plus a first-priority probe for ranked objectives whose equal
 * rewards split into disjoint at-most-one groups. */
#define LOKI_PROFILE_PARTITION 5
/* Partition plus LP branching on a final weighted Boolean objective. */
#define LOKI_PROFILE_BRANCH 6
/* Opt-in LP tree for single Boolean goals up to 128 variables and 256
 * normalized rows. AUTO also supports exact presolve of independent sums,
 * capacity bounds for disjoint choices, grouping of pairwise conflicts
 * and direct SAT search on mixed clauses.
 * Unsupported models, work/conflict limits and explicit initial search
 * or hint priority use the ordinary solver. Wall limits and stops apply. */
#define LOKI_PROFILE_BINARY_TREE 7
#define LOKI_PROFILE_BINARY_AUTO 8

/* Initial guidance for the first objective. Profiles remain in effect,
 * including the coverage profile's persistent LP guidance. */
#define LOKI_INITIAL_DEFAULT 0
#define LOKI_INITIAL_COEFFICIENTS 1 /* objective phases and Boolean priority */
#define LOKI_INITIAL_RELAXATION 2   /* LP phases through the first solution */
#define LOKI_INITIAL_SELECTIVE 3    /* conditional LP phases */

/* Limits and settings for one solve. Start from LOKI_OPTIONS_INIT, which
 * sets size and zeroes the rest: every zero field means no limit or the
 * default. The limits count the whole call.
 *
 *     loki_options o = LOKI_OPTIONS_INIT;
 *     o.time_limit = 25;
 *
 * size lets the struct grow: a later loki that adds fields still reads this
 * one, and a size it doesn't know is LOKI_ERR_ARGUMENT. */
typedef struct loki_options {
  int32_t size;          /* sizeof(loki_options) */
  int32_t profile;       /* LOKI_PROFILE_* (optimization) */
  double time_limit;     /* seconds of wall clock; 0 for none */
  double max_work;       /* seconds of deterministic work, the same on every
                          * run (about a second each on a typical machine);
                          * 0 for none */
  int64_t max_conflicts; /* 0 for none */
  uint64_t seed;         /* large neighbourhood search seed (optimization) */
  loki_stop *stop;       /* NULL for none */
  int32_t initial_search; /* LOKI_INITIAL_* (optimization) */
  /* Use an aligned field beyond the 56-byte layout, including its padding.
   * 1 tries hinted Booleans in caller order after assumptions and propagation
   * until the first conflict or solution. 0 keeps ordinary ordering. */
  int64_t prioritize_hints;
} loki_options;

#define LOKI_OPTIONS_INIT {.size = (int32_t)sizeof(loki_options)}

/* Solves m: LOKI_SAT, LOKI_UNSAT or LOKI_UNKNOWN, or LOKI_ERR_NULL.
 * After LOKI_SAT, loki_value reads the solution. */
int32_t loki_solve(loki_model *m);

/* loki_solve within the limits of opts (NULL for none): a limit or a stop
 * ends it with LOKI_UNKNOWN. Optimization settings have no effect. Errors:
 * LOKI_ERR_NULL, LOKI_ERR_ARGUMENT (an unknown size, profile, initial_search or prioritize_hints, a negative
 * limit, a time_limit or max_work that is NaN or 1e9 or more; nothing
 * changes). */
int32_t loki_solve_opts(loki_model *m, const loki_options *opts);

/* loki_solve_opts with lits[0..n-1] held true for this solve only. m keeps
 * its solver from one solve to the next while the model stays unchanged
 * (hints included), so what it learned carries over: try many assumptions
 * cheaply. On LOKI_UNSAT, loki_failed and loki_broken_rule say what to
 * blame. Errors: those of loki_solve_opts and loki_add_clause. */
int32_t loki_solve_assuming(loki_model *m, const int32_t *lits, int32_t n,
                            const loki_options *opts);

/* 1 if lit is one of the assumptions the last solve, which said LOKI_UNSAT,
 * blames, 0 if not. With none blamed, the model is UNSAT on its own (or
 * its rules are: see loki_broken_rules). Errors: LOKI_ERR_NULL,
 * LOKI_ERR_LITERAL, LOKI_ERR_NO_SOLUTION if the last solve didn't say
 * LOKI_UNSAT. */
int32_t loki_failed(loki_model *m, int32_t lit);

/* Rules: named groups of constraints, to find out why a model is UNSAT.
 * Every clause and sum added between loki_begin_rule and loki_end_rule
 * belongs to the rule, and every solve holds all rules. When one says
 * LOKI_UNSAT, loki_broken_rules and loki_broken_rule name rules that can't
 * all hold together. */

/* Starts a rule called name and returns its label: a literal, true when the
 * rule holds. m keeps a copy of name. Errors: LOKI_ERR_NULL (m or name),
 * LOKI_ERR_ARGUMENT (a rule is already open: they don't nest),
 * LOKI_ERR_LIMIT. Drops the last solution. */
int32_t loki_begin_rule(loki_model *m, const char *name);

/* Ends the open rule and returns LOKI_OK. Errors: LOKI_ERR_NULL,
 * LOKI_ERR_ARGUMENT (no rule is open). */
int32_t loki_end_rule(loki_model *m);

/* How many rules the last solve, which said LOKI_UNSAT, blames; 0 if the
 * model is UNSAT without any. Errors: LOKI_ERR_NULL, LOKI_ERR_NO_SOLUTION
 * if the last solve didn't say LOKI_UNSAT. */
int32_t loki_broken_rules(loki_model *m);

/* The name of blamed rule i, from 0 below loki_broken_rules. The string
 * belongs to m and lasts until its next solve or change. NULL on an error
 * (see loki_last_error): a NULL m, an i out of range, no UNSAT. */
const char *loki_broken_rule(loki_model *m, int32_t i);

/* Hints: values for the solves to try first, like last week's roster. A
 * hint is never a constraint: a solution may break any of them, and adding
 * one keeps the last solution. */

/* Suggests making lit true. Errors: LOKI_ERR_NULL, LOKI_ERR_LITERAL. */
int32_t loki_add_hint(loki_model *m, int32_t lit);

/* Suggests value for integer variable x. Errors: LOKI_ERR_NULL,
 * LOKI_ERR_INT_VAR. */
int32_t loki_add_int_hint(loki_model *m, int32_t x, int64_t value);

/* Solve m for the smallest (largest) objective: the sum of weights[i] over
 * the true lits[i], plus the sum of coefs[i] * vars[i]. weights and coefs
 * may be NULL, meaning 1 each. Returns LOKI_SAT with the best solution
 * (read it with loki_value, loki_int_value and loki_objective_value),
 * LOKI_UNSAT or LOKI_UNKNOWN. Errors: those of loki_add_clause and
 * loki_add_int_linear, LOKI_ERR_OVERFLOW (the objective may span
 * LOKI_SUM_LIMIT / 4), LOKI_ERR_LIMIT. Each call adds one integer variable
 * and one constraint to m. */
int32_t loki_minimize(loki_model *m, const int32_t *lits, const int64_t *weights, int32_t n_lits,
                      const int32_t *vars, const int64_t *coefs, int32_t n_vars);
int32_t loki_maximize(loki_model *m, const int32_t *lits, const int64_t *weights, int32_t n_lits,
                      const int32_t *vars, const int64_t *coefs, int32_t n_vars);

/* One objective for loki_minimize_lex: the sum of weights[i] over the true
 * lits[i], plus the sum of coefs[i] * vars[i]. weights and coefs may be
 * NULL, meaning 1 each. */
typedef struct loki_goal {
  const int32_t *lits;
  const int64_t *weights;
  const int32_t *vars;
  const int64_t *coefs;
  int32_t n_lits;
  int32_t n_vars;
} loki_goal;

/* loki_minimize and loki_maximize within the limits and settings of opts
 * (NULL for none). A limit or a stop ends them with LOKI_SAT and the best
 * solution so far (loki_optimal says 0), or LOKI_UNKNOWN if none was found.
 * Errors: theirs, and LOKI_ERR_ARGUMENT for bad options as for
 * loki_solve_opts. */
int32_t loki_minimize_opts(loki_model *m, const int32_t *lits, const int64_t *weights,
                           int32_t n_lits, const int32_t *vars, const int64_t *coefs,
                           int32_t n_vars, const loki_options *opts);
int32_t loki_maximize_opts(loki_model *m, const int32_t *lits, const int64_t *weights,
                           int32_t n_lits, const int32_t *vars, const int64_t *coefs,
                           int32_t n_vars, const loki_options *opts);

/* Minimizes goals[0..n-1] in priority order: goals[0] first, then goals[1]
 * among the solutions where goals[0] is at its best, and so on. To maximize
 * a goal, negate its weights and coefs. loki_goal_value reads each goal's
 * value; loki_objective_value and loki_objective_bound are about goals[0],
 * loki_optimal about all of them. Results and limits as for
 * loki_minimize_opts. Errors: theirs, LOKI_ERR_NULL (goals with n > 0),
 * LOKI_ERR_COUNT (n < 0), LOKI_ERR_ARGUMENT (n == 0). Each call adds one
 * integer variable and one constraint per goal to m. */
int32_t loki_minimize_lex(loki_model *m, const loki_goal *goals, int32_t n,
                          const loki_options *opts);

/* 1 if lit is true in the last solution, 0 if it's false.
 * Errors, checked in this order: LOKI_ERR_NULL, LOKI_ERR_LITERAL,
 * LOKI_ERR_NO_SOLUTION (no LOKI_SAT solve yet, or the model changed
 * since). Not const: an error is recorded in m. */
int32_t loki_value(loki_model *m, int32_t lit);

/* Writes integer variable x's value in the last solution to *value and
 * returns LOKI_OK. Errors, in this order: LOKI_ERR_NULL (m or value),
 * LOKI_ERR_INT_VAR, LOKI_ERR_NO_SOLUTION. */
int32_t loki_int_value(loki_model *m, int32_t x, int64_t *value);

/* Writes the objective of the last solution to *value and returns LOKI_OK
 * (after loki_minimize_lex, goals[0]'s). Errors: LOKI_ERR_NULL (m or
 * value), LOKI_ERR_NO_SOLUTION unless the last solution came from an
 * optimization. */
int32_t loki_objective_value(loki_model *m, int64_t *value);

/* Writes goal k's value in the last solution to *value and returns LOKI_OK;
 * goal 0 is loki_objective_value. Errors: those of loki_objective_value,
 * LOKI_ERR_ARGUMENT (no goal k). */
int32_t loki_goal_value(loki_model *m, int32_t k, int64_t *value);

/* 1 if the objective of the last solution is proven the best, 0 if a limit
 * or a stop came first. Errors: LOKI_ERR_NULL, LOKI_ERR_NO_SOLUTION unless
 * the last solution came from loki_minimize or loki_maximize. */
int32_t loki_optimal(loki_model *m);

/* Writes the best objective any solution could have to *bound and returns
 * LOKI_OK: when minimizing none costs less, when maximizing none is worth
 * more. Equal to the objective once it's optimal. Errors: LOKI_ERR_NULL
 * (m or bound), LOKI_ERR_NO_SOLUTION unless the last solve was
 * loki_minimize or loki_maximize and said LOKI_SAT or LOKI_UNKNOWN. */
int32_t loki_objective_bound(loki_model *m, int64_t *bound);

/* Lower bound on the last ranked cost with all earlier optima pinned.
 * Returns LOKI_ERR_NO_SOLUTION until a multi-goal solve reaches that stage. */
int32_t loki_final_bound(loki_model *m, int64_t *bound);

/* Snapshot of one optimization. First-solution fields are zero if
 * solutions == 0. first_objective is the value of goal 0 in the first
 * solution, in the caller's direction. proven_goals counts consecutive
 * proven priorities starting with goal 0. */
typedef struct loki_search_stats {
  double first_solution_time; /* wall seconds, including presolve */
  double first_solution_work; /* deterministic seconds */
  double deterministic_time;  /* total deterministic seconds */
  int64_t first_objective;
  int64_t solutions;
  int64_t proven_goals;
  int64_t conflicts;
  int64_t decisions;
  int64_t propagations; /* main solver only, as are restarts and LP choices */
  int64_t restarts;
  int64_t lp_phase_choices;
  int64_t lns_tries;
  int64_t lns_improvements;
} loki_search_stats;

/* Pass sizeof(loki_search_stats) for size. Copies the last optimization's
 * statistics after SAT, UNSAT or UNKNOWN. Returns LOKI_OK, LOKI_ERR_NULL,
 * LOKI_ERR_ARGUMENT for an unknown size, or LOKI_ERR_NO_SOLUTION before an
 * optimization, after a plain solve or after a model change drops results. */
int32_t loki_get_search_stats(loki_model *m, loki_search_stats *stats, int32_t size);

/* Writes to *seconds how long the last optimization took to find its first
 * solution, counted from when the solver started on it (presolve included,
 * checking the arguments not), and returns LOKI_OK. Errors: LOKI_ERR_NULL
 * (m or seconds), LOKI_ERR_NO_SOLUTION unless the last solution came from an
 * optimization. */
int32_t loki_first_solution_time(loki_model *m, double *seconds);

/* Writes to *count how many solutions the last optimization found, each
 * better than the one before (at least 1), and returns LOKI_OK. Errors: those
 * of loki_first_solution_time. */
int32_t loki_solution_count(loki_model *m, int64_t *count);

#ifdef __cplusplus
}
#endif

#endif /* LOKI_H */
