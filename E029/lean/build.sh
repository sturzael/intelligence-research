#!/bin/bash
# Checks everything from scratch: the basic language (E027/lean) first, then leaders and timestamps. Any warning is an error. Needs Lean 4.24.0.
set -e; here=$(cd "$(dirname "$0")" && pwd); out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
cp "$here"/../../E027/lean/*.lean "$here"/../../E027/lean/build.sh "$out"/; bash "$out/build.sh" > /dev/null || { echo "FAILED in E027"; exit 1; }
cp "$here"/*.lean "$out"/; cd "$out"; export LEAN_PATH=. LEAN_BACKTRACE=0
for f in Leaders LWords LRound LHold LFollow LLine LKeep LDone LTurn LFork LDeal LStage LJoint LCutoff; do lean --trust=0 -DwarningAsError=true -o $f.olean $f.lean || { echo "FAILED $f"; exit 1; }; done
lean --trust=0 -DwarningAsError=true LAll.lean && echo "led_cutoff accepted"
