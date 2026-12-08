#!/usr/bin/env bash
# Checks that the committed go/lib archives and go/include/loki.h match the
# source (scripts/build_go_lib.sh rebuilds them), then vets and tests the Go
# binding in go/ against them, with the race detector, and builds the N-queens
# example as one static musl binary, the way a service in an Alpine or FROM
# scratch container would ship it, and runs it. Every C step goes through zig
# (see scripts/env.sh).
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
mkdir -p build

scripts/build_go_lib.sh --check

cd go
export CGO_ENABLED=1
go vet ./...
go test -count=1 -race ./...

LOKI_ZIG_TARGET=x86_64-linux-musl \
	go build -ldflags '-linkmode external -extldflags -static' \
	-o ../build/nqueens-static ./examples/nqueens
../build/nqueens-static > /dev/null
echo "static musl build: ok"
echo "go: all checks passed"
