/* live.c: linked into every C test program, it counts the models and stop
 * flags made and not yet freed, and fails the program at exit if any are
 * left. The linker sends each call of loki_model_new and the others here
 * (-Wl,--wrap=..., see scripts/test_c.sh), and these pass it on to the
 * library's own (__real_...). */
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

#include "loki.h"

loki_model *__real_loki_model_new(void);
void __real_loki_model_free(loki_model *m);
loki_stop *__real_loki_stop_new(void);
void __real_loki_stop_free(loki_stop *s);

static int live_models = 0;
static int live_stops = 0;

loki_model *__wrap_loki_model_new(void) {
    loki_model *m = __real_loki_model_new();
    if (m != NULL) {
        live_models++;
    }
    return m;
}

void __wrap_loki_model_free(loki_model *m) {
    if (m != NULL) {
        live_models--;
    }
    __real_loki_model_free(m);
}

loki_stop *__wrap_loki_stop_new(void) {
    loki_stop *s = __real_loki_stop_new();
    if (s != NULL) {
        live_stops++;
    }
    return s;
}

void __wrap_loki_stop_free(loki_stop *s) {
    if (s != NULL) {
        live_stops--;
    }
    __real_loki_stop_free(s);
}

static void check_all_freed(void) {
    if (live_models != 0 || live_stops != 0) {
        printf("FAIL: %d models and %d stop flags never freed\n", live_models, live_stops);
        fflush(stdout);
        _exit(1);
    }
}

__attribute__((constructor)) static void register_check(void) { atexit(check_all_freed); }
