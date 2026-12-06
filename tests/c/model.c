/* model.c: sums, integers, an objective and error messages through loki.h.
 * Exit code 0 means every check passed. */
#include <stdio.h>
#include <string.h>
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

    /* A van: up to 4 boxes of 3 kg (x) and up to 5 of 2 kg (y), at most
     * 14 kg. A box of x is worth 5, of y 3. Best: x = 4, y = 1, worth 23. */
    int32_t x = loki_new_int(m, 0, 4);
    int32_t y = loki_new_int(m, 0, 5);
    check(x == 0 && y == 1, "integer variables are numbered 0, 1");

    int32_t vars[] = {x, y};
    int64_t kg[] = {3, 2};
    check(loki_add_int_linear(m, vars, kg, 2, LOKI_LE, 14) == LOKI_OK, "add 3x + 2y <= 14");

    int64_t worth[] = {5, 3};
    check(loki_maximize(m, NULL, NULL, 0, vars, worth, 2) == LOKI_SAT, "maximize the value");
    int64_t value = 0, xv = -1, yv = -1;
    check(loki_objective_value(m, &value) == LOKI_OK && value == 23, "best value is 23");
    check(loki_int_value(m, x, &xv) == LOKI_OK && xv == 4, "x is 4");
    check(loki_int_value(m, y, &yv) == LOKI_OK && yv == 1, "y is 1");

    /* A roof box (a Boolean) that needs x <= 2 when it's used. */
    int32_t roof = loki_new_bool(m);
    int32_t x_le_2 = 0;
    check(loki_int_le(m, x, 2, &x_le_2) == LOKI_OK, "make [x <= 2]");
    int32_t roof_needs[] = {-roof, x_le_2};
    check(loki_add_clause(m, roof_needs, 2) == LOKI_OK, "roof -> x <= 2");

    /* At least one of roof, [x <= 2], via a sum. */
    int32_t either[] = {roof, x_le_2};
    check(loki_add_linear(m, either, NULL, 2, LOKI_GE, 1) == LOKI_OK, "roof + [x <= 2] >= 1");
    check(loki_maximize(m, NULL, NULL, 0, vars, worth, 2) == LOKI_SAT, "maximize again");
    check(loki_objective_value(m, &value) == LOKI_OK && value == 22,
          "x <= 2: best is 22 (x = 2, y = 4)");
    check(loki_value(m, x_le_2) == 1, "[x <= 2] holds");

    /* Errors come back as codes with a message. */
    check(loki_add_int_linear(m, vars, kg, 2, 0, 14) == LOKI_ERR_ARGUMENT, "op 0 is refused");
    check(strcmp(loki_last_error(m),
                 "loki_add_int_linear: op 0 is not LOKI_LE, LOKI_GE or LOKI_EQ") == 0,
          "the message names the op");
    check(loki_new_int(m, 0, LOKI_SUM_LIMIT + 1) == LOKI_ERR_OVERFLOW, "too large a domain");
    check(loki_int_ge(m, 7, 1, &x_le_2) == LOKI_ERR_INT_VAR, "no integer variable 7");
    check(loki_objective_value(m, NULL) == LOKI_ERR_NULL, "NULL value pointer");
    check(loki_new_bool(m) > 0 && strcmp(loki_last_error(m), "") == 0,
          "success clears the message");
    check(loki_int_value(m, x, &xv) == LOKI_ERR_NO_SOLUTION, "a change drops the solution");

    loki_model_free(m);
    if (failures == 0) {
        printf("model: all checks passed\n");
    }
    return failures == 0 ? 0 : 1;
}
