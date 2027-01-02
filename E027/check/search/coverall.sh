#!/bin/bash
# every explicit short phase is looked up in the closed set (coverall.cpp)
echo 19 > /proc/self/autogroup
cd "$(dirname "$0")"
for a in "cons 2 3 5 1 1 1" "term 2 5 4 1 1 1" "cons 2 3 0 1 1 1" "agree 3 4 7 1 1 1"; do timeout 900 bin/coverall $a; done
