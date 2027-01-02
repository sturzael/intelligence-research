#!/bin/bash
# the whole search a second time, in Python with separate code, one pair of sizes at a time
echo 19 > /proc/self/autogroup
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
for a in "agree 2 3 1" "agree 2 3 2" "agree 2 3 4" "agree 2 3 5" "agree 2 3 6" "agree 2 3 7" "cons 2 3 1" "cons 2 3 2" "cons 2 3 4" "cons 2 3 5" "cons 2 3 6" "cons 2 3 7" "term 2 5 1" "term 2 5 2" "term 2 5 3" "term 2 5 4" "term 2 5 6" "term 2 5 7" "agree 2 2 3" "cons 2 2 3" "term 2 4 5" \
  "agree 3 4 1" "agree 3 4 2" "agree 3 4 3" "agree 3 4 5" "agree 3 4 6" "agree 3 4 7" "cons 3 4 1" "cons 3 4 2" "cons 3 4 3" "cons 3 4 5" "cons 3 4 6" "cons 3 4 7" "agree 3 3 4" "cons 3 3 4" "term 3 6 7" "term 3 7 5" "term 3 7 6" "agree 3 4 8"; do timeout 600 python3 phases_check.py $a; done
