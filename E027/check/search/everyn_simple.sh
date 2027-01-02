#!/bin/bash
echo 19 > /proc/self/autogroup
cd "$(dirname "$0")"
for d in 1 2 3 4 5 6 7; do bin/everyn $d simple; done
