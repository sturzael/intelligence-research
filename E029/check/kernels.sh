#!/bin/bash
# Sends the finished proof, and eight fakes, through two other checkers:
# nanoda, which shares no code with Lean, and the kernel of a newer Lean (4.37.1). What has to be in ext/ is listed in README.md.
# Works in a new temporary folder (about 1 GB), which it leaves behind and names at the end.
cd "$(dirname "$0")"; export LEAN_BACKTRACE=0
L="Model Base Words Copy Keep Sample Paths Ends Wants StaysCopy Stays Phases Leaders LWords LRound LHold LFollow LLine LKeep LDone LTurn LFork LDeal LStage LJoint LCutoff Search Count Rules Examples Paxos LLimits"
T=$(mktemp -d) || exit 1
mkdir -p out "$T/good"; for m in $L; do cp "../$m.olean" "$T/good/"; done
both() { # runs both checkers on an export file
  python3 nanoda.py "$1" $2 > "$T/o" 2>&1; echo "nanoda: $([ $? = 0 ] && echo ACCEPTED || echo REFUSED)"; grep -v '^ *$' "$T/o" | cut -c1-300 | ${3:-head -4}
  LEAN_PATH=ext/lib437 ext/lean437/bin/lean --run Newest.lean "$1" > "$T/o" 2>&1; echo "Lean 4.37.1: $([ $? = 0 ] && echo ACCEPTED || echo REFUSED)"; cut -c1-300 "$T/o" | head -4
}
echo "== the proof"; LEAN_PATH=ext/lib:$T/good lean --run ExportAll.lean $L > "$T/x"; both "$T/x" "Machines.led_cutoff Machines.paxos_all Machines.paxos4_all Machines.hasty_exactly Machines.covered_exactly" cat
LEAN_PATH=ext/lib lean --run Plant.lean "$T/good" "$T/fake" || exit 1
for f in "$T"/fake/*; do
  echo "== fake: $(basename "$f")"; M="$L"; [ -e "$f/Planted.olean" ] && M="$L Planted"
  LEAN_PATH=ext/lib:$f lean --run ExportAll.lean $M > "$T/x" || { echo "no export"; continue; }
  both "$T/x"
done
echo "temporary folder: $T"
