#!/bin/bash
# Checks every file from scratch (kernel trust level 0, warnings are errors) and prints the
# axioms each theorem rests on.  Needs Lean 4.24.0 only; no Mathlib.
# Usage: ./build.sh, with lean on PATH, or LEAN=/path/to/lean ./build.sh
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|partial)\b' ./*.lean; then
  echo "forbidden word found"; exit 1; fi
for f in Editor Exam Samples Ask; do
  echo "== $f.lean ($(wc -l < "$f.lean") lines)"
  cp "$f.lean" "$tmp/$f.lean"
  # every theorem of the file, by full name
  grep -oE '^theorem [A-Za-z0-9_]+' "$f.lean" | sed "s/^theorem /#print axioms $f./" >> "$tmp/$f.lean"
  "$LEAN" --trust=0 -DwarningAsError=true "$tmp/$f.lean" | tee "$tmp/out"
  [ "$(grep -c '^theorem ' "$f.lean")" = "$(grep -cE "depends on axioms|does not depend" "$tmp/out")" ]
  if grep -oE '\[[^]]*\]' "$tmp/out" | tr -d '[] ' | tr ',' '\n' |
     grep -vxE 'propext|Classical\.choice|Quot\.sound'; then echo "unexpected axiom"; exit 1; fi
done
echo "ALL CHECKED"
