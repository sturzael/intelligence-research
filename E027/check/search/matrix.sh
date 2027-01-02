#!/bin/bash
# matrix.sh <mode> <d> <max size> [noprune] : which size m catches every fault of size n? '.' = nothing found and the search is complete, 'X' = an algorithm breaks it
echo 19 > /proc/self/autogroup
mode=$1; d=$2; M=$3; opt=$4
printf "%s d=%d %s   columns n=1..%d\n" $mode $d "$opt" $M
for m in $(seq 1 $M); do printf "m=%2d " $m; for n in $(seq 1 $M); do if [ $m = $n ]; then printf " -"; continue; fi; if bin/search $mode $d $m $n $opt > out/$mode.$d.$m.$n.$opt.txt; then printf " ."; else printf " X"; fi; done; echo; done
