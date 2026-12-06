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
#define LOKI_ERR_ARGUMENT (-7)    /* an op that isn't LE/GE/EQ, or lo > hi */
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

/* Solves m: LOKI_SAT, LOKI_UNSAT or LOKI_UNKNOWN, or LOKI_ERR_NULL.
 * After LOKI_SAT, loki_value reads the solution. */
int32_t loki_solve(loki_model *m);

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

/* 1 if lit is true in the last solution, 0 if it's false.
 * Errors, checked in this order: LOKI_ERR_NULL, LOKI_ERR_LITERAL,
 * LOKI_ERR_NO_SOLUTION (no LOKI_SAT solve yet, or the model changed
 * since). Not const: an error is recorded in m. */
int32_t loki_value(loki_model *m, int32_t lit);

/* Writes integer variable x's value in the last solution to *value and
 * returns LOKI_OK. Errors, in this order: LOKI_ERR_NULL (m or value),
 * LOKI_ERR_INT_VAR, LOKI_ERR_NO_SOLUTION. */
int32_t loki_int_value(loki_model *m, int32_t x, int64_t *value);

/* Writes the objective of the last solution to *value and returns LOKI_OK.
 * Errors: LOKI_ERR_NULL (m or value), LOKI_ERR_NO_SOLUTION unless the last
 * solution came from loki_minimize or loki_maximize. */
int32_t loki_objective_value(loki_model *m, int64_t *value);

#ifdef __cplusplus
}
#endif

#endif /* LOKI_H */
