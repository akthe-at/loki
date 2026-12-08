#!/usr/bin/env bash
# Builds libloki.so from capi/ and runs the C test programs in tests/c/, all
# with zig (see scripts/env.sh). UndefinedBehaviorSanitizer is on, and
# tests/c/live.c, linked into each program, fails one that forgets
# loki_model_free or loki_stop_free. (zig has no AddressSanitizer.)
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
mkdir -p build

# The tests check behaviour, not speed, so the library is built without
# optimization (about 1 s instead of 14). LOKI_OPT=speed builds it optimized.
odin build capi -build-mode:shared -o:"${LOKI_OPT:-none}" -out:build/libloki.so \
	-extra-linker-flags:-Wl,--version-script=capi/loki.map

wraps=()
for f in loki_model_new loki_model_free loki_stop_new loki_stop_free; do
	wraps+=("-Wl,--wrap=$f")
done

for src in tests/c/*.c; do
	name=$(basename "$src" .c)
	[[ "$name" == live ]] && continue
	"$CC" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -g \
		-fsanitize=undefined -fno-sanitize-recover=undefined -Iinclude \
		"$src" tests/c/live.c -Lbuild -lloki -lpthread "${wraps[@]}" \
		-Wl,-rpath,'$ORIGIN' -o "build/$name"
	"build/$name"
done
