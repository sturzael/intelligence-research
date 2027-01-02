#!/bin/bash
echo 19 > /proc/self/autogroup
cd "$(dirname "$0")"
for a in "2 0" "2 8" "2 1" "2 4" "2 2" "3 0" "3 8" "3 1" "3 9" "3 4" "3 12" "3 5"; do timeout 400 bin/rules $a simple; done
for a in "4 8" "5 8"; do timeout 400 bin/rules $a simple; done
