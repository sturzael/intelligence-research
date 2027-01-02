#!/bin/bash
# Termination alone: can n machines hang although d+1 never hang (d+1 may disagree)? d+1 is known to be too few in the core language.
echo 19 > /proc/self/autogroup; cd "$(dirname "$0")"; runs=0; bad=0
run() { runs=$((runs+1)); timeout 900 ./search "$@" quiet || bad=$((bad+1)); }
for m in "" "lead" "ts" "ts lead" "rand" "rand lead"; do
  case "$m" in ts*) c2="any0,any1,mts1,all1";; *) c2="any0,any1,min1,all1";; esac
  for n in 2 4 5 6 7; do run 2 3 $n term $c2 $m; done
done
for m in "ts" "ts lead"; do for c in any0,any1,any2,mts2,all2 any0,any1,mts1,mts2,all2 any0,any1,mts1,all1,all2; do for n in 3 5 6 7; do run 3 4 $n term $c $m; done; done; done
echo "$runs runs, $bad with a counterexample or not finished"
