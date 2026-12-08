#!/usr/bin/env bash
# Builds libloki.a from capi/, then vets and tests the Go binding in go/, with
# the race detector. If zig is installed, it also builds the N-queens example
# as one static musl binary (CC="zig cc"), the way a service in an Alpine or
# FROM scratch container would ship it, and runs it.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build

# The tests check behaviour, not speed, so the library is built without
# optimization. LOKI_OPT=speed builds it optimized. Odin adds to an existing
# archive instead of replacing it, and the linker would take the first (old)
# copy of each function, so the old archive goes first.
rm -f build/libloki.a
odin build capi -build-mode:static -no-entry-point -o:"${LOKI_OPT:-none}" -out:build/libloki.a

cd go
go vet ./...
go test -count=1 -race ./...

if command -v zig > /dev/null; then
	CGO_ENABLED=1 CC="zig cc -target x86_64-linux-musl" \
		go build -ldflags '-linkmode external -extldflags -static' \
		-o ../build/nqueens-static ./examples/nqueens
	../build/nqueens-static > /dev/null
	echo "static musl build: ok"
fi
echo "go: all checks passed"
