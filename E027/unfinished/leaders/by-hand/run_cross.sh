#!/bin/bash
# Cross-checks of the fast program against the naive simulators. usage: run_cross.sh seed seconds_per_case
echo 19 > /proc/self/autogroup; cd "$(dirname "$0")"; s=$1; t=$2
for cfg in "2 3 4" "2 1 2" "3 4 2" "3 3 1" "2 3 5" "4 2 3" "3 4 3" "1 2 4"; do
  for m in core lead ts ts+lead rand rand+lead; do
    set -- $cfg
    if [ "$1" = 1 ] && [[ "$m" == ts* ]]; then continue; fi
    timeout 200 python3 crosscheck2.py $s $t $1 $2 $3 $m
    timeout 200 python3 crosscheck3.py $s $t $1 $2 $3 $m
  done
done
echo DONE
