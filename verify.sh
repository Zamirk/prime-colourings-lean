#!/usr/bin/env bash
# Run with Lean 4.33.1 and the pinned Mathlib on the search path.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check-XXXXXXXX")
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for mod in Bits Obstruction Construction Cutoff; do
  lean -j1 -M4800 -DElab.async=false -o "$out/$mod.olean" "$mod.lean"
done
lean -j1 -M4800 -DElab.async=false Audit.lean | tee "$out/audit.txt"
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 11
for name in $(sed -n 's!^#print axioms !!p' Audit.lean); do
  expected="depends on axioms: [propext, Classical.choice, Quot.sound]"
  grep -Fxq "'$name' $expected" "$out/audit.txt" || {
    echo "Unexpected axioms for $name" >&2
    exit 1
  }
done
for mod in Bits Obstruction Construction Cutoff; do
  LEAN_NUM_THREADS=1 leanchecker -v "$mod"
done
echo 'Kernel replay completed.'
