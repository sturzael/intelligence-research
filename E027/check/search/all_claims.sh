#!/bin/bash
cd "$(dirname "$0")"
# claims 1 and 2: m = d+1 against every n up to 15 (the limit of the code)
mode=$1
for d in 1 2 3 4 5 6 7; do ./sweep.sh $mode $d $((d+1)) 1 15; done
