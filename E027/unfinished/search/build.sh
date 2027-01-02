#!/bin/bash
# Compiles every tool into bin/. The *_bug_* tools contain one planted mistake each and exist only to show that the checks would notice it.
echo 19 > /proc/self/autogroup
cd SCRATCH/cut/break && mkdir -p bin final
cc() { o=$1; s=$2; shift 2; g++ -O3 -march=native -std=c++20 -Wall -Wextra -Wno-misleading-indentation -Wno-unused-function "$@" -o bin/$o $s || echo "FAILED $o"; }
cc evaltool evaltool.cpp; cc brute brute.cpp; cc search search.cpp; cc everyn everyn.cpp; cc cover cover.cpp; cc dump dump.cpp; cc table table.cpp; cc nor2 nor2.cpp; cc rules rules.cpp; cc abstest abstest.cpp; cc abscmp abscmp.cpp
for b in MOST THRESHOLD BLANK; do cc evaltool_bug_$b evaltool.cpp -DPLANT_BUG_$b; done
for b in SHORT PRUNE; do cc cover_bug_$b cover.cpp -DPLANT_BUG_$b; cc search_bug_$b search.cpp -DPLANT_BUG_$b; done
cc abstest_bug_CELL abstest.cpp -DPLANT_BUG_CELL; cc abstest_bug_CELL2 abstest.cpp -DPLANT_BUG_CELL2; cc coverall coverall.cpp
