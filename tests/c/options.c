/* options.c: limits, a stop from another thread, rules, assumptions, hints
 * and ranked goals, through loki.h. Exit code 0 means every check passed. */
#include <pthread.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "loki.h"

static int failures = 0;

static void check(int ok, const char *what) {
    if (!ok) {
        printf("FAIL: %s\n", what);
        failures++;
    }
}

/* 13 pigeons in 12 holes, at most one per hole as pairwise clauses: UNSAT,
 * and far too hard to prove in a test. */
static void pigeonhole(loki_model *m) {
    enum { P = 13, H = 12 };
    int32_t in[P][H];
    for (int p = 0; p < P; p++) {
        for (int h = 0; h < H; h++) {
            in[p][h] = loki_new_bool(m);
        }
        loki_add_clause(m, in[p], H);
    }
    for (int h = 0; h < H; h++) {
        for (int p = 0; p < P; p++) {
            for (int q = p + 1; q < P; q++) {
                int32_t pair[] = {-in[p][h], -in[q][h]};
                loki_add_clause(m, pair, 2);
            }
        }
    }
}

struct stopper {
    loki_stop *stop;
};

static void *stop_soon(void *arg) {
    struct timespec wait = {0, 50 * 1000 * 1000};
    nanosleep(&wait, NULL);
    loki_stop_request(((struct stopper *)arg)->stop);
    return NULL;
}

static double seconds_since(struct timespec start) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (double)(now.tv_sec - start.tv_sec) + (double)(now.tv_nsec - start.tv_nsec) / 1e9;
}

static void limits_and_stop(void) {
    loki_model *m = loki_model_new();
    pigeonhole(m);

    loki_options o = LOKI_OPTIONS_INIT;
    check(o.size == (int32_t)sizeof(loki_options) && o.time_limit == 0 && o.stop == NULL,
          "LOKI_OPTIONS_INIT sets size and zeroes the rest");
    o.max_conflicts = 100;
    check(loki_solve_opts(m, &o) == LOKI_UNKNOWN, "a conflict limit stops the solve");
    o.max_conflicts = 0;
    o.time_limit = -1;
    check(loki_solve_opts(m, &o) == LOKI_ERR_ARGUMENT, "a negative time limit is refused");
    loki_options no_size = {0};
    check(loki_solve_opts(m, &no_size) == LOKI_ERR_ARGUMENT, "options without a size are refused");

    /* Another thread stops a solve with no limits of its own. */
    loki_options s = LOKI_OPTIONS_INIT;
    struct stopper st = {loki_stop_new()};
    s.stop = st.stop;
    pthread_t thread;
    struct timespec start;
    clock_gettime(CLOCK_MONOTONIC, &start);
    pthread_create(&thread, NULL, stop_soon, &st);
    check(loki_solve_opts(m, &s) == LOKI_UNKNOWN, "a stop from another thread ends the solve");
    pthread_join(thread, NULL);
    check(seconds_since(start) < 5, "the stop is seen soon");
    check(loki_solve_opts(m, &s) == LOKI_UNKNOWN, "a set flag stays set");
    loki_stop_free(st.stop);
    loki_model_free(m);
}

static void rules_and_assumptions(void) {
    loki_model *m = loki_model_new();
    int32_t a = loki_new_bool(m), b = loki_new_bool(m);

    int32_t only_a = loki_begin_rule(m, "only a");
    int32_t not_b[] = {-b};
    loki_add_clause(m, not_b, 1);
    check(loki_end_rule(m) == LOKI_OK, "end a rule");
    loki_begin_rule(m, "both");
    int32_t ab[] = {a, b};
    loki_add_linear(m, ab, NULL, 2, LOKI_EQ, 2);
    loki_end_rule(m);

    check(loki_solve(m) == LOKI_UNSAT, "the rules clash");
    check(loki_broken_rules(m) == 2, "both rules are to blame");
    int names = 0;
    for (int32_t i = 0; i < loki_broken_rules(m); i++) {
        const char *name = loki_broken_rule(m, i);
        names += name != NULL && (strcmp(name, "only a") == 0 || strcmp(name, "both") == 0);
    }
    check(names == 2, "broken rules are named");
    check(loki_failed(m, only_a) == 1, "a rule's label is a failed assumption");

    loki_model *n = loki_model_new();
    int32_t x = loki_new_bool(n), y = loki_new_bool(n);
    int32_t not_both[] = {-x, -y};
    loki_add_clause(n, not_both, 2);
    int32_t both[] = {x, y};
    check(loki_solve_assuming(n, both, 2, NULL) == LOKI_UNSAT, "assuming both is UNSAT");
    check(loki_failed(n, x) == 1 && loki_failed(n, y) == 1, "both assumptions are to blame");
    check(loki_solve_assuming(n, both, 1, NULL) == LOKI_SAT, "assuming x alone is SAT");
    check(loki_value(n, y) == 0, "and y is false");

    /* A whole hinted solution comes back as it is. */
    check(loki_add_hint(n, -x) == LOKI_OK && loki_add_hint(n, y) == LOKI_OK, "add hints");
    check(loki_solve(n) == LOKI_SAT && loki_value(n, x) == 0 && loki_value(n, y) == 1,
          "the hints are tried first");
    loki_model_free(n);
    loki_model_free(m);
}

static void ranked_goals(void) {
    loki_model *m = loki_model_new();
    int32_t x = loki_new_int(m, 0, 9), y = loki_new_int(m, 0, 9);
    int32_t xy[] = {x, y};
    loki_add_int_linear(m, xy, NULL, 2, LOKI_GE, 10);

    /* First the smallest x + y, then the smallest x among those. */
    int64_t minus_y[] = {1};
    loki_goal goals[2] = {{.vars = xy, .n_vars = 2}, {.vars = xy, .coefs = minus_y, .n_vars = 1}};
    loki_options opts = LOKI_OPTIONS_INIT;
    opts.profile = LOKI_PROFILE_FULL_ROOT;
    opts.initial_search = LOKI_INITIAL_RELAXATION;
    check(loki_minimize_lex(m, goals, 2, &opts) == LOKI_SAT, "minimize two goals");
    loki_search_stats stats;
    check(loki_get_search_stats(m, &stats, sizeof stats) == LOKI_OK && stats.proven_goals == 2,
          "both priorities proven");
    int64_t v0 = -1, v1 = -1;
    loki_goal_value(m, 0, &v0);
    loki_goal_value(m, 1, &v1);
    check(v0 == 10 && v1 == 1, "x + y = 10, then x = 1");
    check(loki_optimal(m) == 1, "proven optimal");
    int64_t bound = -1;
    check(loki_objective_bound(m, &bound) == LOKI_OK && bound == 10, "the bound meets the cost");
    opts.profile = LOKI_PROFILE_ADAPTIVE;
    opts.initial_search = LOKI_INITIAL_DEFAULT;
    check(loki_minimize_lex(m, goals, 2, &opts) == LOKI_SAT && loki_optimal(m) == 1,
          "adaptive ranked proof");
    check(loki_goal_value(m, 1, &v1) == LOKI_OK && v1 == 1, "adaptive second priority");
    opts.max_work = 1e-12;
    check(loki_minimize_lex(m, goals, 2, &opts) == LOKI_UNKNOWN, "adaptive limit");
    opts.profile = LOKI_PROFILE_BOUNDS;
    opts.max_work = 0;
    check(loki_minimize_lex(m, goals, 2, &opts) == LOKI_SAT && loki_optimal(m) == 1,
          "bounds ranked proof");
    check(loki_goal_value(m, 1, &v1) == LOKI_OK && v1 == 1, "bounds second priority");
    opts.profile = LOKI_PROFILE_PARTITION;
    check(loki_minimize_lex(m, goals, 2, &opts) == LOKI_SAT && loki_optimal(m) == 1,
          "partition profile supports integer goals");
    check(loki_goal_value(m, 1, &v1) == LOKI_OK && v1 == 1, "partition second priority");
    opts.profile = LOKI_PROFILE_BRANCH;
    check(loki_minimize_lex(m, goals, 2, &opts) == LOKI_SAT, "branch profile");
    check(loki_final_bound(m, &bound) == LOKI_OK && bound == 1, "final ranked bound");
    check(loki_final_bound(m, NULL) == LOKI_ERR_NULL, "null bound");
    loki_new_bool(m);
    check(loki_final_bound(m, &bound) == LOKI_ERR_NO_SOLUTION, "stale bound");
    loki_model_free(m);
}

/* How soon an optimization found its first solution, and how many it found. */
static void first_solution(void) {
    loki_model *m = loki_model_new();
    double seconds = -1;
    int64_t count = -1;
    check(loki_first_solution_time(m, &seconds) == LOKI_ERR_NO_SOLUTION, "no time before optimizing");
    check(loki_solution_count(m, &count) == LOKI_ERR_NO_SOLUTION, "no count before optimizing");

    int32_t x = loki_new_int(m, 0, 9), y = loki_new_int(m, 0, 9);
    int32_t xy[] = {x, y};
    loki_add_int_linear(m, xy, NULL, 2, LOKI_GE, 10);
    struct timespec start;
    clock_gettime(CLOCK_MONOTONIC, &start);
    check(loki_minimize(m, NULL, NULL, 0, xy, NULL, 2) == LOKI_SAT, "minimize x + y");
    double elapsed = seconds_since(start);
    check(loki_first_solution_time(m, &seconds) == LOKI_OK, "the first solution's time");
    check(seconds > 0 && seconds <= elapsed, "it is within the call");
    check(loki_solution_count(m, &count) == LOKI_OK && count >= 1, "at least one solution");
    check(loki_first_solution_time(m, NULL) == LOKI_ERR_NULL, "a NULL seconds");
    check(loki_solution_count(m, NULL) == LOKI_ERR_NULL, "a NULL count");

    loki_new_bool(m);
    check(loki_first_solution_time(m, &seconds) == LOKI_ERR_NO_SOLUTION, "a change drops the time");
    check(loki_solution_count(m, &count) == LOKI_ERR_NO_SOLUTION, "and the count");
    loki_model_free(m);
}

static void prioritize_hints(void) {
    _Static_assert(offsetof(loki_options, prioritize_hints) == 56, "preserve legacy padding");
    _Static_assert(sizeof(loki_options) == 64, "options size");
    loki_model *m = loki_model_new();
    int32_t pair[] = {loki_new_bool(m), loki_new_bool(m)};
    check(loki_add_exactly_one(m, pair, 2) == LOKI_OK, "one choice");
    check(loki_add_hint(m, pair[1]) == LOKI_OK, "hint second choice");
    loki_options opts = LOKI_OPTIONS_INIT;
    opts.size = 56;
    opts.prioritize_hints = -1;
    check(loki_solve_opts(m, &opts) == LOKI_SAT && loki_value(m, pair[0]) == 1,
          "previous options ignore trailing field");
    opts.size = sizeof opts;
    check(loki_solve_opts(m, &opts) == LOKI_ERR_ARGUMENT && loki_value(m, pair[0]) == 1,
          "invalid priority leaves previous solution intact");
    /* Priority affects order. An unchanged solver keeps its saved phases. */
    opts.prioritize_hints = 1;
    check(loki_solve_opts(m, &opts) == LOKI_SAT && loki_value(m, pair[0]) == 1,
          "retry keeps saved phase");
    check(loki_add_hint(m, pair[1]) == LOKI_OK, "refresh hint on changed model");
    check(loki_solve_opts(m, &opts) == LOKI_SAT && loki_value(m, pair[1]) == 1,
          "prioritize second choice");
    loki_model_free(m);
}

static void initial_search(void) {
    _Static_assert(offsetof(loki_options, initial_search) == 48, "original options layout");
    loki_model *m = loki_model_new();
    loki_options opts = LOKI_OPTIONS_INIT;
    loki_search_stats stats = {0};
    int32_t a = loki_new_bool(m), b = loki_new_bool(m);
    int32_t both[] = {a, b};
    int64_t weight = 7;
    loki_add_exactly_one(m, both, 2);
    check(loki_get_search_stats(NULL, &stats, sizeof stats) == LOKI_ERR_NULL, "null model");
    check(loki_get_search_stats(m, NULL, sizeof stats) == LOKI_ERR_NULL, "null stats");
    check(loki_get_search_stats(m, &stats, sizeof stats) == LOKI_ERR_NO_SOLUTION, "no stats yet");

    /* A legacy caller owns only the prefix. Poison the bytes beyond it. */
    opts.size = 48;
    opts.initial_search = -1;
    check(loki_maximize_opts(m, &b, &weight, 1, NULL, NULL, 0, &opts) == LOKI_SAT,
          "original options still work");
    opts.size = sizeof opts;
    check(loki_maximize_opts(m, &b, &weight, 1, NULL, NULL, 0, &opts) == LOKI_ERR_ARGUMENT,
          "reject unknown initial search");
    check(loki_get_search_stats(m, &stats, sizeof stats) == LOKI_OK &&
          stats.first_objective == 0 && stats.solutions == 2, "default stats survive bad options");

    opts.initial_search = LOKI_INITIAL_SELECTIVE;
    check(loki_maximize_opts(m, &b, &weight, 1, NULL, NULL, 0, &opts) == LOKI_SAT, "selective");
    check(loki_get_search_stats(m, &stats, sizeof stats - 1) == LOKI_ERR_ARGUMENT &&
          stats.solutions == 2, "refuse wrong size without writing");
    check(loki_get_search_stats(m, &stats, sizeof stats) == LOKI_OK &&
          stats.first_objective == 7 && stats.solutions == 1 && stats.lp_phase_choices > 0 &&
          stats.first_solution_work > 0 && stats.deterministic_time >= stats.first_solution_work,
          "LP guidance finds the best solution first");

    opts.stop = loki_stop_new();
    loki_stop_request(opts.stop);
    check(loki_minimize_opts(m, &a, NULL, 1, NULL, NULL, 0, &opts) == LOKI_UNKNOWN, "stopped");
    loki_stop_free(opts.stop);
    check(loki_get_search_stats(m, &stats, sizeof stats) == LOKI_OK &&
          stats.first_objective == 0 && stats.solutions == 0 && stats.proven_goals == 0 &&
          stats.first_solution_time == 0 && stats.first_solution_work == 0, "fresh UNKNOWN stats");
    loki_add_clause(m, NULL, 0);
    check(loki_minimize(m, &a, NULL, 1, NULL, NULL, 0) == LOKI_UNSAT, "infeasible");
    check(loki_get_search_stats(m, &stats, sizeof stats) == LOKI_OK && stats.solutions == 0,
          "UNSAT stats");
    loki_solve(m);
    check(loki_get_search_stats(m, &stats, sizeof stats) == LOKI_ERR_NO_SOLUTION,
          "plain solve clears stats");
    loki_model_free(m);
}

int main(void) {
    limits_and_stop();
    rules_and_assumptions();
    ranked_goals();
    first_solution();
    prioritize_hints();
    initial_search();
    if (failures > 0) {
        printf("%d checks failed\n", failures);
        return 1;
    }
    printf("options: all checks passed\n");
    return 0;
}
