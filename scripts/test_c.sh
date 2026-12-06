#!/usr/bin/env bash
# Builds libloki.so from capi/ and runs the C test programs in tests/c/.
# AddressSanitizer is on, so a program that forgets loki_model_free fails.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build

# The tests check behaviour, not speed, so the library is built without
# optimization (about 1 s instead of 14). LOKI_OPT=speed builds it optimized.
odin build capi -build-mode:shared -o:"${LOKI_OPT:-none}" -out:build/libloki.so \
	-extra-linker-flags:-Wl,--version-script=capi/loki.map

for src in tests/c/*.c; do
	name=$(basename "$src" .c)
	cc -std=c11 -Wall -Wextra -Werror -g -fsanitize=address -Iinclude "$src" \
		-Lbuild -lloki -Wl,-rpath,'$ORIGIN' -o "build/$name"
	"build/$name"
done

