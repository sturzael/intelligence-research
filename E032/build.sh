#!/bin/bash
# Checks everything from scratch in a temporary folder. Any warning is an error. Needs Lean 4.24.0 on PATH, no Mathlib. About a minute.
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT; cp "$(dirname "$0")"/lean/*.lean "$out"/; cd "$out"; export LEAN_PATH=. LEAN_BACKTRACE=0
for f in Defs Inv Gen Peel Strip Near1 Near2 Near3 Main Cayley; do lean --trust=0 -DwarningAsError=true -o $f.olean $f.lean || { echo "FAILED $f"; exit 1; }; done
lean --trust=0 -DwarningAsError=true Axioms.lean && echo "all files accepted"
