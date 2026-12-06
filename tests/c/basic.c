/* basic.c: solves a small model through loki.h and checks every answer.
 * Exit code 0 means every check passed. */
#include <stdio.h>
#include "loki.h"

static int failures = 0;

static void check(int ok, const char *what) {
    if (!ok) {
        printf("FAIL: %s\n", what);
        failures++;
    }
}

int main(void) {
    loki_model *m = loki_model_new();
    check(m != NULL, "loki_model_new returns a model");

    int32_t a = loki_new_bool(m);
    check(a == 1, "first variable is 1");

    int32_t b = loki_new_bool(m);
    check(b == 2, "second variable is 2");

    int32_t a_or_b[] = {a, b};
    check(loki_add_clause(m, a_or_b, 2) == LOKI_OK, "add a or b");

    int32_t not_a[] = {-a};
    check(loki_add_clause(m, not_a, 1) == LOKI_OK, "add not a");
    check(loki_add_clause(NULL, not_a, 1) == LOKI_ERR_NULL, "reject a null model");

    int32_t bad[] = {a, 7};
    check(loki_add_clause(m, bad, 2) == LOKI_ERR_LITERAL, "reject a clause containing variable 7");

    check(loki_solve(m) == LOKI_SAT, "model is satisfiable");
    check(loki_value(m, a) == 0, "a is false");
    check(loki_value(m, b) == 1, "b is true");
    check(loki_value(m, -b) == 0, "not b is false");

    int32_t not_b[] = {-b};
    check(loki_add_clause(m, not_b, 1) == LOKI_OK, "add not b");
    check(loki_value(m, b) == LOKI_ERR_NO_SOLUTION, "adding a clause clears the saved solution");
    check(loki_solve(m) == LOKI_UNSAT, "model is unsatisfiable");

    loki_model_free(m);
    if (failures == 0) {
        printf("basic: all checks passed\n");
    }
    return failures == 0 ? 0 : 1;
}
