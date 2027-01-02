#!/bin/bash
# The random runs, two at a time. Each line of out/slow.txt is one run of `slow run`.
cd "$(dirname "$0")"; rm -f out/run_*.txt
for s in 1 2; do for mix in 30 85; do for d in 1 2 3; do for st in 0 1; do echo "$((100*s+mix)) 2500 $d $st 5 $mix"; done; done; done; done > out/jobs
for st in 0 1; do echo "901 1000 4 $st 5 85"; done >> out/jobs
xargs -P2 -L1 sh -c './slow run "$@" > out/run_$3_$4_$1.txt 2>&1' x < out/jobs; cat out/run_*.txt > out/slow.txt; echo finished >> out/slow.txt
