#!/bin/bash
# claims 1 and 2 against every real size n = 1..15 once more with the final program, d = 1..4: a check on sweep_agree.out and sweep_cons.out, which an earlier build wrote
echo 19 > /proc/self/autogroup
cd "$(dirname "$0")"
for mode in agree cons; do for d in 1 2 3 4; do m=$((d+1)); for n in $(seq 1 15); do [ $n = $m ] && continue; f=out/final.$mode.$d.$m.$n.txt; bin/search $mode $d $m $n > $f
  echo "$mode d=$d m=$m n=$n: $(grep -c 'nothing found, search complete' $f) orders of guards complete with nothing found, $(grep -c BROKEN $f) broken; phases kept $(grep -oE 'phases [0-9]+,' $f | grep -oE '[0-9]+' | paste -sd+ | bc); states $(grep -oE 'looked at [0-9]+' $f | grep -oE '[0-9]+' | paste -sd+ | bc)"; done; done; done
