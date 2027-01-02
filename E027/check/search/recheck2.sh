#!/bin/bash
# the independent re-check with relations from count2.py, at sizes that machine-by-machine code cannot reach
echo 19 > /proc/self/autogroup
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
for a in "agree 2 3 7" "cons 2 3 6" "cons 2 3 7" "term 2 5 6" "term 2 5 7" "agree 3 4 6" "agree 3 4 7" "agree 3 4 8" "cons 3 4 6" "cons 3 4 7" "cons 3 4 8" "term 3 7 4" "term 3 7 5" "term 3 7 6" "term 3 7 8" "term 3 6 7" "agree 4 5 6" "agree 4 5 7" "agree 4 5 9" "cons 4 5 6" "cons 4 5 9"; do timeout 500 python3 recheck.py $a count2; done
