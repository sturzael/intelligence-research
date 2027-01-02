#!/bin/bash
# d = 4: one-phase lemmas for every phase. Runs that take more than twenty minutes are reported as TIMEOUT.
echo 19 > /proc/self/autogroup; cd "$(dirname "$0")"
for n in $*; do python3 lemmas.py 4 $n lead,ts+lead,rand+lead 2 1200; done
echo finished
