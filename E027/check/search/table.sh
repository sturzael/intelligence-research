#!/bin/bash
echo 19 > /proc/self/autogroup
cd "$(dirname "$0")"
for d in 1 2 3 4; do bin/table $d 15; done
