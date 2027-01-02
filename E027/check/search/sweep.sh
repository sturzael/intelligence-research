#!/bin/bash
# sweep.sh <mode> <d> <m> <n from> <n to> : one line per n, one file with everything
echo 19 > /proc/self/autogroup
cd "$(dirname "$0")"
mode=$1; d=$2; m=$3
for n in $(seq $4 $5); do [ $n = $m ] && continue; f=out/sweep.$mode.$d.$m.$n.txt
  s=$(date +%s); bin/search $mode $d $m $n > $f; e=$(date +%s)
  echo "$mode d=$d m=$m n=$n: $(grep -c 'nothing found, search complete' $f) orders of guards complete with nothing found, $(grep -c BROKEN $f) broken; phases kept $(grep -oE 'phases [0-9]+,' $f | grep -oE '[0-9]+' | paste -sd+ | bc); states $(grep -oE 'looked at [0-9]+' $f | grep -oE '[0-9]+' | paste -sd+ | bc); $((e-s))s"; done
