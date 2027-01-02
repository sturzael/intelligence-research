#!/bin/bash
# All one-phase lemmas IN, DEC, STAY, Q and K (see argument.txt, section 1), for every phase and every maximal chain of guards.
echo 19 > /proc/self/autogroup; cd "$(dirname "$0")"
python3 lemmas.py 1 1,3,4,5,6,7 lead,ts+lead,rand+lead 1 600 > out_lemmas_d1.txt
python3 lemmas.py 2 2,4,5,6,7,8,9,10 lead,ts+lead,rand+lead 1 900 > out_lemmas_d2.txt
python3 lemmas.py 3 3,5,6,7 lead,ts+lead,rand+lead 1 900 > out_lemmas_d3.txt
python3 lemmas.py 3 8,9 lead,ts+lead,rand+lead 1 900 > out_lemmas_d3b.txt
