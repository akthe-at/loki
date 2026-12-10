/* minmax.c: extrema, absolute value and mixed sums through loki.h. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "loki.h"

static void expect_value(loki_model *m, int32_t x, int64_t want) {
    int64_t value;
    assert(loki_int_value(m, x, &value) == LOKI_OK);
    assert(value == want);
}

static void test_constraints(void) {
    loki_model *m = loki_model_new();
    int32_t x = loki_new_int(m, -5, -5);
    int32_t y = loki_new_int(m, -2, -2);
    int32_t largest = loki_new_int(m, -10, 10);
    int32_t smallest = loki_new_int(m, -10, 10);
    int32_t input = loki_new_int(m, -3, 3);
    int32_t magnitude = loki_new_int(m, 0, 10);
    int32_t total = loki_new_int(m, 0, 30);
    int32_t worked = loki_new_bool(m);
    int32_t off = loki_new_bool(m);

    assert(loki_add_max_equality(m, largest, (int32_t[]){x, y}, 2) == LOKI_OK);
    assert(loki_add_min_equality(m, smallest, (int32_t[]){x, y}, 2) == LOKI_OK);
    assert(loki_add_abs_equality(m, magnitude, input) == LOKI_OK);
    assert(loki_add_clause(m, &worked, 1) == LOKI_OK);
    assert(loki_add_clause(m, (int32_t[]){-off}, 1) == LOKI_OK);
    assert(loki_add_mixed_linear(m, (int32_t[]){worked, off}, (int64_t[]){8, 12}, 2,
                                 (int32_t[]){x, total}, (int64_t[]){-2, -1}, 2, LOKI_EQ,
                                 0) == LOKI_OK);

    for (int32_t value = -3; value <= 3; value += 3) {
        int32_t lit;
        assert(loki_int_eq(m, input, value, &lit) == LOKI_OK);
        assert(loki_solve_assuming(m, &lit, 1, NULL) == LOKI_SAT);
        expect_value(m, largest, -2);
        expect_value(m, smallest, -5);
        expect_value(m, magnitude, value < 0 ? -value : value);
        expect_value(m, total, 18);
    }
    loki_model_free(m);
}

static void test_validation(void) {
    loki_model *m = loki_model_new();
    int32_t x = loki_new_int(m, 0, 1);
    int32_t huge = loki_new_int(m, 0, LOKI_SUM_LIMIT);
    int32_t fixed = loki_new_int(m, LOKI_SUM_LIMIT, LOKI_SUM_LIMIT);
    int32_t lit = loki_new_bool(m);
    int32_t xs[] = {x, huge};
    assert(loki_solve(m) == LOKI_SAT);

    assert(loki_add_max_equality(NULL, x, &x, 1) == LOKI_ERR_NULL);
    assert(loki_add_max_equality(m, x, NULL, 0) == LOKI_ERR_ARGUMENT);
    assert(loki_add_min_equality(m, x, NULL, 0) == LOKI_ERR_ARGUMENT);
    assert(loki_add_max_equality(m, x, NULL, 1) == LOKI_ERR_NULL);
    assert(loki_add_min_equality(m, x, NULL, -1) == LOKI_ERR_COUNT);
    assert(loki_add_max_equality(m, -1, &x, 1) == LOKI_ERR_INT_VAR);
    assert(loki_add_min_equality(m, x, (int32_t[]){x, -1}, 2) == LOKI_ERR_INT_VAR);
    assert(loki_add_abs_equality(m, x, -1) == LOKI_ERR_INT_VAR);
    assert(loki_add_max_equality(m, x, xs, 2) == LOKI_ERR_OVERFLOW);
    assert(loki_add_min_equality(m, x, xs, 2) == LOKI_ERR_OVERFLOW);
    assert(loki_add_abs_equality(m, x, huge) == LOKI_ERR_OVERFLOW);
    assert(loki_add_abs_equality(m, fixed, fixed) == LOKI_ERR_OVERFLOW);

    assert(loki_add_mixed_linear(m, &lit, NULL, -1, &x, NULL, 1, LOKI_EQ, 0) == LOKI_ERR_COUNT);
    assert(loki_add_mixed_linear(m, &lit, NULL, 1, NULL, NULL, -1, LOKI_EQ, 0) == LOKI_ERR_COUNT);
    assert(loki_add_mixed_linear(m, NULL, NULL, 1, &x, NULL, 1, LOKI_EQ, 0) == LOKI_ERR_NULL);
    assert(loki_add_mixed_linear(m, &lit, NULL, 1, NULL, NULL, 1, LOKI_EQ, 0) == LOKI_ERR_NULL);
    assert(loki_add_mixed_linear(m, (int32_t[]){0}, NULL, 1, &x, NULL, 1, LOKI_EQ, 0) ==
           LOKI_ERR_LITERAL);
    assert(loki_add_mixed_linear(m, &lit, NULL, 1, (int32_t[]){-1}, NULL, 1, LOKI_EQ, 0) ==
           LOKI_ERR_INT_VAR);
    assert(loki_add_mixed_linear(m, &lit, NULL, 1, &x, NULL, 1, 0, 0) == LOKI_ERR_ARGUMENT);
    /* Each side fits alone, but their total spread exceeds the bound. */
    assert(loki_add_mixed_linear(m, &lit, (int64_t[]){LOKI_SUM_LIMIT}, 1, &x, NULL, 1, LOKI_EQ,
                                 0) == LOKI_ERR_OVERFLOW);
    assert(loki_add_mixed_linear(m, NULL, NULL, 0, &huge, (int64_t[]){INT64_MIN}, 1, LOKI_EQ, 0) ==
           LOKI_ERR_OVERFLOW);
    /* Each term's spread fits in i128, but adding five of them would overflow it. */
    int32_t wide_vars[] = {huge, huge, huge, huge, huge};
    int64_t wide_coefs[] = {INT64_MIN, INT64_MIN, INT64_MIN, INT64_MIN, INT64_MIN};
    assert(loki_add_mixed_linear(m, NULL, NULL, 0, wide_vars, wide_coefs, 5, LOKI_EQ, 0) ==
           LOKI_ERR_OVERFLOW);
    assert(loki_add_mixed_linear(m, NULL, NULL, 0, NULL, NULL, 0, LOKI_EQ, INT64_MIN) ==
           LOKI_ERR_OVERFLOW);
    int64_t value;
    assert(loki_int_value(m, x, &value) == LOKI_OK);
    assert(loki_solve(m) == LOKI_SAT);
    assert(loki_add_mixed_linear(m, NULL, NULL, 0, NULL, NULL, 0, LOKI_EQ, 0) == LOKI_OK);
    assert(loki_int_value(m, x, &value) == LOKI_ERR_NO_SOLUTION);
    loki_model_free(m);
}

static void test_native_constraint_updates_solver(void) {
    loki_model *m = loki_model_new();
    int32_t x = loki_new_int(m, 0, 0);
    int32_t target = loki_new_int(m, 1, 1);
    assert(loki_solve(m) == LOKI_SAT);
    /* target >= x is already true. Only the native constraint needs adding. */
    assert(loki_add_max_equality(m, target, &x, 1) == LOKI_OK);
    assert(loki_solve(m) == LOKI_UNSAT);
    loki_model_free(m);
}

static void test_rules(void) {
    for (int kind = 0; kind < 4; kind++) {
        loki_model *m = loki_model_new();
        int32_t x = loki_new_int(m, 0, 0);
        int32_t target = loki_new_int(m, -2, 2);
        int32_t lit = loki_new_bool(m);
        assert(loki_add_clause(m, &lit, 1) == LOKI_OK);
        assert(loki_begin_rule(m, "helper") > 0);
        switch (kind) {
        case 0:
            assert(loki_add_max_equality(m, target, &x, 1) == LOKI_OK);
            break;
        case 1:
            assert(loki_add_min_equality(m, target, &x, 1) == LOKI_OK);
            break;
        case 2:
            assert(loki_add_abs_equality(m, target, x) == LOKI_OK);
            break;
        case 3:
            assert(loki_add_mixed_linear(m, &lit, NULL, 1, &target, NULL, 1, LOKI_EQ, 1) ==
                   LOKI_OK);
            break;
        }
        assert(loki_end_rule(m) == LOKI_OK);
        assert(loki_solve(m) == LOKI_SAT);
        expect_value(m, target, 0);
        assert(loki_begin_rule(m, "pin") > 0);
        assert(loki_add_int_linear(m, &target, NULL, 1, LOKI_EQ, kind == 1 ? -1 : 1) == LOKI_OK);
        assert(loki_end_rule(m) == LOKI_OK);
        assert(loki_solve(m) == LOKI_UNSAT);
        assert(loki_broken_rules(m) == 2);
        const char *first = loki_broken_rule(m, 0);
        const char *second = loki_broken_rule(m, 1);
        assert((strcmp(first, "helper") == 0 && strcmp(second, "pin") == 0) ||
               (strcmp(first, "pin") == 0 && strcmp(second, "helper") == 0));
        loki_model_free(m);
    }
}

int main(void) {
    test_constraints();
    test_validation();
    test_native_constraint_updates_solver();
    test_rules();
    puts("minmax: all checks passed");
    return 0;
}
