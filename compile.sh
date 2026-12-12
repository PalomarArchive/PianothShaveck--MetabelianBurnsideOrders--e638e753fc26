#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
: "${OUT:?Specify external build directory}"
: "${LEAN:?Specify versioned lean binary}"
mkdir -p "$OUT"
export LEAN_PATH="$OUT:$LEAN_PATH"
for module in "$@"; do
  echo "Compiling $module"
  "$LEAN" -j1 -M3850 --root="$PWD" -o "$OUT/$module.olean" "$module.lean"
done

