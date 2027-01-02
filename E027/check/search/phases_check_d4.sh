#!/bin/bash
# the separate Python search at d = 4, against n = 6, two threads
echo 19 > /proc/self/autogroup
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
timeout 1200 python3 phases_check.py agree 4 5 6 > final/phases_check_d4_agree.out 2>&1 &
timeout 1200 python3 phases_check.py cons 4 5 6 > final/phases_check_d4_cons.out 2>&1 &
wait
