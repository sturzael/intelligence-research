#!/bin/bash
# One-phase lemmas for many random phases, d = 4, 5, 6, and for n < d without "conv, then positive share".
echo 19 > /proc/self/autogroup; cd "$(dirname "$0")"
python3 given.py 4 4,6,7,8,9,10 lead,ts+lead,rand+lead 5000 11
python3 given.py 5 5,7,8,9,11 lead,ts+lead,rand+lead 2500 12
python3 given.py 6 6,8,9,11,13 lead,ts+lead,rand+lead 1200 13
python3 given.py 4 1,2,3 lead,ts+lead,rand+lead 5000 14 soft
python3 given.py 5 1,2,3,4 lead,ts+lead,rand+lead 2500 15 soft
echo finished
