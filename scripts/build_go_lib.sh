#!/usr/bin/env bash
# Builds the static libraries the Go package links, and copies loki.h next to
# them, so that `go get` works without Odin: go/lib/<os>_<arch>/libloki.a and
# go/include/loki.h are committed. Run it after any change to loki's Odin code
# or to include/loki.h, and commit the result.
#
#   scripts/build_go_lib.sh          rebuild go/lib and go/include
#   scripts/build_go_lib.sh --check  rebuild elsewhere and fail if the
#                                    committed copies differ (test_go.sh)
#
# The archives are reproducible: the same source and Odin version give the
# same bytes on any machine, in any folder. Paths in them start at "loki/" and
# "odin/" (-path-prefix-map). Strip random suffixes from object names
# when present. Recent compilers can emit libloki.o directly.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh

check=false
if [[ "${1:-}" == "--check" ]]; then
	check=true
elif [[ $# -gt 0 ]]; then
	sed -n '2,14p' "$0" | sed 's/^# \{0,1\}//'
	exit 2
fi

TARGETS=(linux_amd64 linux_arm64)
root=$(odin root)
root=${root%/}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

out=go
if $check; then
	out="$work/go"
fi
mkdir -p "$out/include"
cp include/loki.h "$out/include/loki.h"

for target in "${TARGETS[@]}"; do
	mkdir -p "$work/$target/objects" "$out/lib/$target"
	odin build capi -build-mode:static -no-entry-point -o:speed -target:"$target" \
		"-path-prefix-map:$PWD=loki" "-path-prefix-map:$root=odin" \
		-out:"$work/$target/libloki.a"
	(
		cd "$work/$target/objects"
		zig ar x ../libloki.a
		for f in *.o; do
			if [[ $f =~ ^(.+)-[0-9a-f]+\.o$ ]]; then
				mv "$f" "${BASH_REMATCH[1]}.o"
			fi
		done
	)
	archive="$(cd "$out/lib/$target" && pwd)/libloki.a"
	rm -f "$archive"
	# D: zero timestamps, owners and modes. LC_ALL=C sorts the same everywhere.
	(cd "$work/$target/objects" && LC_ALL=C ls -- *.o | xargs zig ar rcsD "$archive")
done

if $check; then
	stale=()
	cmp -s go/include/loki.h "$out/include/loki.h" || stale+=(go/include/loki.h)
	for target in "${TARGETS[@]}"; do
		cmp -s "go/lib/$target/libloki.a" "$out/lib/$target/libloki.a" ||
			stale+=("go/lib/$target/libloki.a")
	done
	if [[ ${#stale[@]} -gt 0 ]]; then
		echo "out of date: ${stale[*]}" >&2
		echo "run scripts/build_go_lib.sh (with Odin $LOKI_ODIN_VERSION) and commit the result" >&2
		exit 1
	fi
	echo "go/lib and go/include are up to date"
fi
