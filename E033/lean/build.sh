#!/bin/bash
# Checks every file from scratch (Lean 4.24.0 on PATH). Any warning is an error.
cd "$(dirname "$0")"; export LEAN_PATH=. LEAN_BACKTRACE=0; rm -f ./*.olean
for f in Model Count Char Heard Suff Need Reach Moves Disagree Hang Cutoff Examples Printed Halves; do lean --trust=0 -DwarningAsError=true -o $f.olean $f.lean || { echo "FAILED $f"; exit 1; }; done
lean --trust=0 -DwarningAsError=true All.lean && echo "all files accepted"
