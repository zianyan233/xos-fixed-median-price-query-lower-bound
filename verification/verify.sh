#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [ "$#" -gt 1 ]; then echo 'Usage: bash verification/verify.sh [prebuilt-mathlib-directory]' >&2; exit 2; fi
if [ "$#" -eq 1 ]; then
  export LEAN_BIN MATHLIB_PATH
  LEAN_BIN="$(cd "$1" && lake env which lean)"
  MATHLIB_PATH="$(cd "$1" && lake env printenv LEAN_PATH)"
fi
export VERIFY_OUT="${VERIFY_OUT:-$PWD/verification/rerun}"
mkdir -p "$VERIFY_OUT"
python3 -B verification/verify.py
python3 -B verification/stress.py | tee "$VERIFY_OUT/stress.log"
cmp "$VERIFY_OUT/stress.log" verification/stress.log
# The first line names the host architecture. verify.py checks Lean's
# release and commit independently, so compare every subsequent line.
cmp <(tail -n +2 "$VERIFY_OUT/kernel.log") <(tail -n +2 verification/kernel.log)
echo "All kernel reports and stress counts reproduce exactly."
