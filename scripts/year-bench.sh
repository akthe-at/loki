#!/usr/bin/env bash
# Run the three quota representations serially, rotating the first arm.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
export ZIG_GLOBAL_CACHE_DIR="${ZIG_GLOBAL_CACHE_DIR:-$PWD/build/zig-cache}"
out=${1:-build/year-$(date +%Y%m%d-%H%M%S)}
mkdir -p "$out"
if [[ -e $out/trials.tsv ]]; then
    echo "Choose a fresh output directory" >&2
    exit 1
fi
{
    git rev-parse HEAD
    odin version
    uname -sm
    grep -m1 'model name' /proc/cpuinfo
    sha256sum ./*.odin examples/year/main.odin scripts/year-bench.sh
} > "$out/manifest.txt"
printf '%s\n' 'build seed arm status build_ns build_peak_kib solve_ns peak_kib conflicts decisions work propagated reasons reason_literals longest prop_ns analyze_ns linear_explain_ns' | tr ' ' '\t' > "$out/trials.tsv"
arms=(native counter minimum)
for build in speed diagnostic; do
    flags=(-o:speed)
    if [[ $build == diagnostic ]]; then flags+=(-define:LOKI_PROFILE=true); fi
    odin build examples/year "${flags[@]}" -out:"$out/$build"
    for seed in {1..10}; do
        for offset in 0 1 2; do
            args=(--benchmark --min 25 --seed "$seed")
            case ${arms[(seed-1+offset)%3]} in
                native) args+=(--native) ;;
                counter) args+=(--counter) ;;
                minimum) args+=(--min-counter) ;;
            esac
            row=$("$out/$build" "${args[@]}")
            printf '%s %s\n' "$build" "$row" | tr ' ' '\t' | tee -a "$out/trials.tsv"
        done
    done
done
python3 benchmarks/year/report.py "$out"
