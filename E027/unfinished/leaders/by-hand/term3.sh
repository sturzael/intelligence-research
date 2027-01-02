#!/bin/bash
# Termination alone for d = 3 without timestamps: n machines hang, d+1 = 4 never hang (they may disagree).
echo 19 > /proc/self/autogroup; cd "$(dirname "$0")"; runs=0; bad=0
for m in "" "lead" "rand" "rand lead"; do for n in 3 5 6 7; do for c in any0,any1,min1,all1,all2 any0,any1,min1,min2,all2 any0,any1,any2,min2,all2 any0,any1,any2,mst2,all2; do
  runs=$((runs+1)); timeout 900 ./search 3 4 $n term $c $m quiet || bad=$((bad+1)); done; done; done
echo "$runs runs, $bad with a counterexample or not finished"
