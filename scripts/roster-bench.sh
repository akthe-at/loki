#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
suite=${1:-tiny}
dir=${2:-build/roster-$(date +%Y%m%d-%H%M%S)}
if [[ $suite == replay ]]; then
    python3 benchmarks/roster/runner.py replay "${2:?provide run directory}"
else
    source scripts/env.sh
    export ZIG_GLOBAL_CACHE_DIR="${ZIG_GLOBAL_CACHE_DIR:-$PWD/build/zig-cache}"
    mkdir -p build
    flags=(-o:speed)
    if [[ ${LOKI_LNS_PROFILE:-0} == 1 ]]; then
        flags+=(-define:LOKI_LNS_PROFILE=true)
    fi
    odin build benchmarks/roster "${flags[@]}" -out:build/roster-bench
    if [[ -n ${BENCH_PYTHON:-} ]]; then
        "$BENCH_PYTHON" benchmarks/roster/runner.py "$suite" "$dir"
    else
        uv run --no-project -p 3.13 --with ortools==9.15.6755 python benchmarks/roster/runner.py "$suite" "$dir"
    fi
fi
python3 benchmarks/roster/report.py "$dir"
