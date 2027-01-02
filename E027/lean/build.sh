#!/bin/bash
# Checks every file from scratch. Any warning is an error.
cd "$(dirname "$0")"; export LEAN_PATH=. LEAN_BACKTRACE=0; rm -f ./*.olean
for f in Model Base Words Copy Keep Sample Paths Ends Wants StaysCopy Stays Phases Cutoff Count Rules Examples Extra Edges Termination Table Published; do lean --trust=0 -DwarningAsError=true -o $f.olean $f.lean || { echo "FAILED $f"; exit 1; }; done
lean --trust=0 -DwarningAsError=true All.lean && echo "all files accepted"
