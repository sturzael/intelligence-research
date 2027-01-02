#!/bin/bash
# The published bound: 2d+1 machines for agreement alone and for termination alone, now with leaders, against other sizes n. Expected to fail only for n < d.
echo 19 > /proc/self/autogroup; cd "$(dirname "$0")"; runs=0; bad=0
for m in "lead" "lead ts" "lead rand"; do
  case "$m" in *ts) c2="any0,any1,mts1,all1"; c3="any0,any1,mts1,all1,all2 any0,any1,mts1,mts2,all2 any0,any1,any2,mts2,all2";; *) c2="any0,any1,min1,all1"; c3="any0,any1,min1,all1,all2 any0,any1,min1,min2,all2 any0,any1,any2,min2,all2 any0,any1,any2,mst2,all2";; esac
  for q in agree term; do
    for n in 1 2 3 4 6; do for c in $c2; do runs=$((runs+1)); timeout 600 ./search 2 5 $n $q $c $m quiet || bad=$((bad+1)); done; done
    for n in 2 3; do for c in $c3; do runs=$((runs+1)); timeout 600 ./search 3 7 $n $q $c $m quiet || bad=$((bad+1)); done; done
  done
done
echo "$runs runs, $bad with a counterexample or not finished"
