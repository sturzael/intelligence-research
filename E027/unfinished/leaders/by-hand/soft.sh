#!/bin/bash
# leaders with fewer than d machines: no convergecast is directly followed by a positive share (flag soft). Lemma mode and word search.
echo 19 > /proc/self/autogroup; cd "$(dirname "$0")"; bad=0; runs=0
run() { runs=$((runs+1)); timeout 900 ./search "$@" quiet soft || { bad=$((bad+1)); echo "NOT FINE $*"; }; }
for m in "ts lead" "lead" "lead rand"; do
  case "$m" in ts*) c2="any0,any1,mts1,all1"; c3="any0,any1,mts1,all1,all2 any0,any1,mts1,mts2,all2 any0,any1,any2,mts2,all2";; *) c2="any0,any1,min1,all1"; c3="any0,any1,min1,all1,all2 any0,any1,min1,min2,all2 any0,any1,any2,min2,all2 any0,any1,any2,mst2,all2";; esac
  for c in $c2; do run 2 3 1 all $c $m lemma; run 2 3 1 agree $c $m; run 2 3 1 cons $c $m; done
  for n in 2 1; do for c in $c3; do run 3 4 $n all $c $m lemma; run 3 4 $n agree $c $m; run 3 4 $n cons $c $m; done; done
done
echo "$runs runs, $bad not fine"
