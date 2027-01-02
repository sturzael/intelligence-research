#!/bin/bash
# Word search with the final program: can n machines disagree (agree) or hang (cons) although d+1 machines do neither? All maximal chains, all lists of phases.
echo 19 > /proc/self/autogroup; cd "$(dirname "$0")"
python3 drive.py 1 2 1,3,4,5,6 core,lead,rand,rand+lead,ts,ts+lead agree,cons
python3 drive.py 2 3 1,2,4,5,6,7,8,9,10 core,lead,rand,rand+lead,ts,ts+lead agree,cons
python3 drive.py 3 4 1,2,3,5,6,7,8,9,10 core,lead,rand,rand+lead,ts,ts+lead agree,cons
echo finished
