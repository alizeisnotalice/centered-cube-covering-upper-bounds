#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
if [[ -z "${MATHLIB_LEAN_PATH:-}" ]]; then
  tooling="$(cd ../../tooling && pwd)"
  MATHLIB_LEAN_PATH="$(cat "$tooling/mathlib-lean-path.txt")"
  LEAN_BIN="$tooling/lean-4.36.0-linux/bin/lean"
fi
export LEAN_PATH="$PWD/build:$MATHLIB_LEAN_PATH"
while IFS= read -r f; do
  "${LEAN_BIN:-lean}" -j1 -o "build/$(basename "$f" .lean).olean" "$f"
done < REPLAY-SOURCES.txt
