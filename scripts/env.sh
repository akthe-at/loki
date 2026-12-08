# env.sh is sourced by the other scripts, from the repo's root. Every build
# goes through zig: Odin links with scripts/zig-cc (ODIN_CLANG_PATH), and so do
# cgo and the C tests (CC). It also checks the Odin version loki is built with.

LOKI_ODIN_VERSION=dev-2026-12

if ! command -v zig > /dev/null; then
	echo "zig is needed to build loki: https://ziglang.org/download/" >&2
	exit 1
fi
if ! command -v odin > /dev/null; then
	echo "Odin $LOKI_ODIN_VERSION is needed to build loki: https://github.com/odin-lang/Odin/releases/tag/$LOKI_ODIN_VERSION" >&2
	exit 1
fi
if [[ "$(odin version)" != *"$LOKI_ODIN_VERSION"* ]]; then
	echo "warning: loki is built with Odin $LOKI_ODIN_VERSION, not $(odin version)" >&2
fi

export ODIN_CLANG_PATH="$PWD/scripts/zig-cc"
export CC="$PWD/scripts/zig-cc"
