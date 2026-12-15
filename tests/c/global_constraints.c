#include <assert.h>
#include <stdio.h>
#include "loki.h"

static void validation(void) {
    loki_model *m = loki_model_new();
    int32_t x = loki_new_int(m, 3, 3);
    assert(loki_add_all_different(m, &x, 1) == LOKI_OK);
    int64_t value;
    assert(loki_solve(m) == LOKI_SAT);
    assert(loki_int_value(m, x, &value) == LOKI_OK && value == 3);
    int32_t wide = loki_new_int(m, 0, LOKI_SUM_LIMIT);
    assert(loki_solve(m) == LOKI_SAT);
    assert(loki_add_all_different(NULL, NULL, 0) == LOKI_ERR_NULL);
    assert(loki_add_all_different(m, NULL, 1) == LOKI_ERR_NULL);
    assert(loki_add_all_different(m, NULL, -1) == LOKI_ERR_COUNT);
    assert(loki_add_all_different(m, (int32_t[]){-1}, 1) == LOKI_ERR_INT_VAR);
    assert(loki_add_all_different(m, (int32_t[]){x, wide}, 2) == LOKI_ERR_LIMIT);
    assert(loki_add_automaton(NULL, NULL, 0, 1, 0, NULL, 0, NULL, 0) == LOKI_ERR_NULL);
    assert(loki_add_automaton(m, &x, 1, 0, 0, NULL, 0, NULL, 0) == LOKI_ERR_ARGUMENT);
    assert(loki_add_automaton(m, &x, 1, 1, -1, NULL, 0, NULL, 0) == LOKI_ERR_ARGUMENT);
    assert(loki_add_automaton(m, &x, 1, 1, 0, NULL, 1, NULL, 0) == LOKI_ERR_NULL);
    assert(loki_add_automaton(m, &x, 1, 1, 0, NULL, 0, NULL, 1) == LOKI_ERR_NULL);
    assert(loki_add_automaton(m, &x, 1, 1, 0, NULL, 0, NULL, -1) == LOKI_ERR_COUNT);
    assert(loki_add_automaton(m, &x, 1, 1, 0, &x, 1, &(loki_transition){0, 3, 1}, 1)
           == LOKI_ERR_ARGUMENT);
    assert(loki_add_automaton(m, &x, 1, INT32_MAX, 0, NULL, 0, NULL, 0) == LOKI_ERR_LIMIT);
    assert(loki_int_value(m, x, &value) == LOKI_OK && value == 3);
    assert(loki_add_all_different(m, NULL, 0) == LOKI_OK);
    assert(loki_int_value(m, x, &value) == LOKI_ERR_NO_SOLUTION);
    loki_model_free(m);
}

int main(void) {
    validation();
    loki_model *m = loki_model_new();
    int32_t xs[] = {loki_new_int(m, -1, 0), loki_new_int(m, -1, 0)};
    loki_transition edges[] = {{0, -1, 1}, {1, 0, 2}, {1, -1, 2}};
    int32_t final = 2;
    assert(loki_add_automaton(m, xs, 2, 3, 0, &final, 1, edges, 3) == LOKI_OK);
    assert(loki_add_all_different(m, xs, 2) == LOKI_OK);
    assert(loki_solve(m) == LOKI_SAT);
    int64_t value;
    assert(loki_int_value(m, xs[0], &value) == LOKI_OK && value == -1);
    assert(loki_int_value(m, xs[1], &value) == LOKI_OK && value == 0);
    assert(loki_begin_rule(m, "empty") > 0);
    assert(loki_add_automaton(m, NULL, 0, 1, 0, NULL, 0, NULL, 0) == LOKI_OK);
    assert(loki_end_rule(m) == LOKI_OK);
    assert(loki_solve(m) == LOKI_UNSAT && loki_broken_rules(m) == 1);
    loki_model_free(m);
    puts("constraints: all checks passed");
}
