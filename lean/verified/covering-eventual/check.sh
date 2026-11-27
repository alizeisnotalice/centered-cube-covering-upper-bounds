#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
B="$(cd .. && pwd)"
P="$B/centered-cube/lean/.lake/packages"
export LEAN_PATH="$PWD/build:$(find "$P" -path '*/.lake/build/lib/lean' -type d -printf '%p:' | sed 's/:$//')"
LEAN="$B/toolchain/lean-4.36.0-linux/bin/lean"
for f in "$@"; do
  "$LEAN" -j1 -o "build/$(basename "$f" .lean).olean" "$f"
done
