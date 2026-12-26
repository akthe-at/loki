#!/usr/bin/env bash
# Fresh builds and independent validation for the single-objective benchmark.
set -euo pipefail
cd "$(dirname "$0")/.."
suite=${1:-smoke}
if [[ $suite == replay ]]; then
    exec python3 benchmarks/optimization/runner.py replay "${2:?provide run directory}"
fi
dir=${2:-build/optimization-$(date +%Y%m%d-%H%M%S)}
if (( $# >= 2 )); then shift 2; elif (( $# == 1 )); then shift; fi
source scripts/env.sh
export ZIG_GLOBAL_CACHE_DIR="${ZIG_GLOBAL_CACHE_DIR:-$PWD/build/zig-cache}"
mkdir -p "$dir"
if [[ -f "$dir/manifest.json" ]]; then
    echo "Run already exists in $dir. Pick a new directory or use replay." >&2
    exit 1
fi
export BENCH_REVISION BENCH_COMPILER
BENCH_REVISION=$(git rev-parse HEAD 2>/dev/null || echo unknown)
if [[ $BENCH_REVISION != unknown ]] && ! git diff --quiet HEAD -- '*.odin' benchmarks/optimization; then
    BENCH_REVISION+=-dirty
fi
BENCH_COMPILER=$(odin version)
odin build benchmarks/optimization -build-mode:dll -o:speed \
    -define:LOKI_PB_PROFILE=true -out:"$dir/adapter.so"
if [[ -n ${BENCH_PYTHON:-} ]]; then
    python=("$BENCH_PYTHON")
else
    python=(uv run --no-project -p 3.13 --with ortools==9.15.6755 python)
fi
"${python[@]}" benchmarks/optimization/runner.py "$suite" "$dir" --library "$dir/adapter.so" "$@"
