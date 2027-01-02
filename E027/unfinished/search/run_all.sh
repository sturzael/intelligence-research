#!/bin/bash
# Reproduces the checks and searches with the tools from build.sh. Outputs go to final/. One thread. The long extras (sweep.sh, table.sh, everyn_simple.sh up to d=7, rules.sh, recheck.sh, cmp_naive at n=4) have their own scripts.
echo 19 > /proc/self/autogroup
export PYTHONDONTWRITEBYTECODE=1
cd SCRATCH/cut/break
say() { echo "[$(date +%H:%M:%S)] $*" >> final/progress.out; }
say start
{ for a in "1 200 71" "2 300 72" "3 120 73"; do python3 cmp_naive.py bin/evaltool $a 2 2 3 200; done; for a in "1 200 81" "2 300 82" "3 80 83"; do python3 cmp_naive.py bin/brute $a 2 2 3 200; done; } > final/val_naive.out 2>&1; say naive
{ python3 cmp_brute.py bin/evaltool bin/brute 1 2000 201; python3 cmp_brute.py bin/evaltool bin/brute 2 5000 202 3 3 3; python3 cmp_brute.py bin/evaltool bin/brute 3 5000 203 3 3 3; python3 cmp_brute.py bin/evaltool bin/brute 4 3000 204; python3 cmp_brute.py bin/evaltool bin/brute 5 400 205; python3 cmp_brute.py bin/evaltool bin/brute 6 15 206 1 2 2; } > final/val_brute.out 2>&1; say brute
{ for a in "2 400 1" "3 400 2" "4 300 4" "5 200 5" "6 150 6" "7 100 7" "8 60 8" "9 40 9" "11 15 11" "13 6 13"; do python3 count2.py bin/evaltool $a; done; for a in "7 80 21 6" "8 60 22 7" "13 6 23 6" "15 5 24 7" "9 40 25 4" "11 20 26 5"; do python3 count2.py bin/evaltool $a; done; } > final/val_count2.out 2>&1; say count2
timeout 600 python3 candidates2.py > final/candidates.out 2>&1; say candidates
{ for d in 1 2 3; do bin/abscmp $d; done; } > final/abscmp.out 2>&1; say abscmp
{ bin/abstest 1 15 400 1 simple; bin/abstest 2 15 400 2 simple; bin/abstest 3 15 400 3 simple; bin/abstest 4 15 200 4 simple; bin/abstest 5 15 100 5 simple; bin/abstest 6 15 60 6 simple; bin/abstest 7 15 40 7 simple; } > final/abstest_simple.out 2>&1; say abstest_simple
{ bin/abstest 1 15 400 1; bin/abstest 2 15 400 2; bin/abstest 3 15 400 3; bin/abstest 4 15 150 4; bin/abstest 5 15 60 5; } > final/abstest_lp.out 2>&1; say abstest_lp
{ bin/cover agree 2 3 4 20000 1; bin/cover cons 2 3 5 20000 2; bin/cover cons 2 3 5 20000 3 noprune; bin/cover term 2 4 5 20000 4; bin/cover agree 3 4 5 5000 5; bin/cover cons 3 4 7 5000 6; bin/cover cons 2 3 0 20000 7; bin/cover cons 3 4 0 3000 8; } > final/cover.out 2>&1; say cover
{ for b in MOST THRESHOLD BLANK; do for a in "2 1000 301" "3 1000 302" "4 300 303"; do python3 cmp_brute.py bin/evaltool_bug_$b bin/brute $a; done; python3 cmp_naive.py bin/evaltool_bug_$b 2 200 304 2 2 3 100; python3 cmp_naive.py bin/evaltool_bug_$b 3 60 305 2 2 3 100; done | cut -c1-330
  for b in SHORT PRUNE; do echo "== closed set built with planted bug $b"; bin/cover_bug_$b cons 2 3 5 20000 2; bin/cover_bug_$b term 2 4 5 20000 4; bin/cover_bug_$b cons 3 4 7 5000 6; for a in "agree 2 2 3" "cons 2 2 3" "term 2 4 5" "term 3 6 7"; do echo "search with bug $b, $a: $(bin/search_bug_$b $a | grep -c BROKEN) orders broken (without the bug: $(bin/search $a | grep -c BROKEN))"; done; done
  echo "== all-sizes system with planted bug CELL"; bin/abstest_bug_CELL 2 9 100 1; } > final/planted.out 2>&1; say planted
{ for d in 2 3 4 5; do bin/everyn $d; done; } > final/everyn_lp.out 2>&1; say everyn_lp
{ for d in 1 2 3 4; do bin/everyn $d simple; done; } > final/everyn_simple.out 2>&1; say everyn_simple
{ for d in 1 2 3; do bin/everyn $d simple noprune; done; } > final/everyn_noprune.out 2>&1; say everyn_noprune
{ for d in 2 3 4; do for a in "agree $d $d" "cons $d $d" "term $d $((2*d))"; do echo "$a against every n at once: $(bin/search $a 0 | grep -c BROKEN) of $(bin/search $a 0 | grep -c 'guards {') orders of guards broken"; done; done; } > final/controls.out 2>&1; say controls
python3 witness.py > final/witness.out 2>&1; say witness
{ for d in 2 3 4 5; do bin/nor2 $d simple; done; } > final/nor2.out 2>&1; say nor2
say done
