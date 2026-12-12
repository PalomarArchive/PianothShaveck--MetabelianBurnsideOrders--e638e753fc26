#!/bin/bash
# POSIX systems with bash, Lean 4 via elan and the locked Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
: "${OUT:?Use an absolute, new build directory outside the sources}"
[[ "$OUT" = /* && ! -e "$OUT" ]] || { echo "OUT must be a new absolute path"; exit 1; }
if [[ -z "${LEAN_PATH:-}" ]]; then
  LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
LEAN=${LEAN:-$(elan which lean)}
export LEAN_PATH LEAN OUT
"$LEAN" --version
mapfile -t modules < modules.txt
bash compile.sh "${modules[@]}"
