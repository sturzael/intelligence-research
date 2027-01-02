#!/bin/sh
# Rebuilds everything from scratch in a temporary folder. Needs Lean 4.24.0 on PATH, no Mathlib. About 40 seconds.
set -e
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
cp "$(dirname "$0")"/lean/*.lean "$out"/; cd "$out"
LEAN=${LEAN:-lean}
$LEAN --version
if grep -nE "sorry|native_decide|^axiom|unsafe|implemented_by|@\[extern" *.lean; then echo "forbidden word found"; exit 1; fi
for f in Defs Lower Engine Certs Route Upper Main Cayley Pairs Sanity Axioms; do
  echo "== $f"
  LEAN_PATH=. $LEAN --trust=0 -DwarningAsError=true -o $f.olean $f.lean
done
echo "BUILD OK"
