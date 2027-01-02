#!/bin/bash
# the same searches with no pruning at all: only identical behaviours are merged
echo 19 > /proc/self/autogroup
cd "$(dirname "$0")"
for a in "2 3" "3 4"; do set -- $a; for mode in agree cons; do for n in 0 1 2 3 4 5 6 7 8 9 10 11; do [ $n = $2 ] && continue; s=$(date +%s); bin/search $mode $1 $2 $n noprune > out/np.$mode.$1.$2.$n.txt; r=$?; echo "$mode d=$1 m=$2 n=$n: exit $r (0 = nothing found), $(grep -c 'search complete' out/np.$mode.$1.$2.$n.txt) orders complete, phases $(grep -oE 'phases [0-9]+,' out/np.$mode.$1.$2.$n.txt | grep -oE '[0-9]+' | paste -sd+ | bc), states $(grep -oE 'looked at [0-9]+' out/np.$mode.$1.$2.$n.txt | grep -oE '[0-9]+' | paste -sd+ | bc), $(( $(date +%s) - s ))s"; done; done; done
for a in "2 5" "3 7"; do set -- $a; for n in 0 $(seq 1 $2); do [ $n = $2 ] && continue; s=$(date +%s); bin/search term $1 $2 $n noprune > out/np.term.$1.$2.$n.txt; r=$?; echo "term d=$1 m=$2 n=$n: exit $r, $(grep -c 'search complete' out/np.term.$1.$2.$n.txt) orders complete, phases $(grep -oE 'phases [0-9]+,' out/np.term.$1.$2.$n.txt | grep -oE '[0-9]+' | paste -sd+ | bc), $(( $(date +%s) - s ))s"; done; done
