#!/bin/bash
echo 19 > /proc/self/autogroup
cd "$(dirname "$0")"
bin/abstest 1 15 400 1; bin/abstest 2 15 400 2; bin/abstest 3 15 400 3; bin/abstest 4 15 150 4
