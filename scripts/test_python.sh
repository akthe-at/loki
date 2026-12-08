#!/usr/bin/env bash
# Builds libloki.so from capi/ (with zig: see scripts/env.sh), then runs the
# Python binding's tests and its examples. -B keeps Python from writing
# __pycache__ folders into the repo.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
mkdir -p build

# The tests check behaviour, not speed, so the library is built without
# optimization. LOKI_OPT=speed builds it optimized.
odin build capi -build-mode:shared -o:"${LOKI_OPT:-none}" -out:build/libloki.so \
	-extra-linker-flags:-Wl,--version-script=capi/loki.map

python3 -I -B -m unittest discover -s python/tests
python3 -I -B python/examples/sudoku.py > /dev/null
python3 -I -B python/examples/nqueens.py > /dev/null
echo "python: all checks passed"
