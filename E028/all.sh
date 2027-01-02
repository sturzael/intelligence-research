#!/bin/bash
# Every run of E028, one after the other. Arguments are passed on (for example --pilot --lines 4). Finished runs are not repeated.
cd "$(dirname "$0")"; R=raw; [[ " $* " == *" --pilot "* ]] && R=pilot/raw
go() { local f="$R/$(echo "$1" | tr ' ' '-').json"; [ -e "$f" ] || python3 run.py $1 "${@:2}" || exit 1; }
for w in same shuffled; do for a in fixed self peer; do go "rounds $w $a" "$@"; done; done
go "rounds same success" "$@"; go "rounds same coin" "$@"
for e in untrained self peer success; do go "editors same $e" "$@"; done; for e in untrained self; do go "editors shuffled $e" "$@"; done
for w in same shuffled; do go "transfer $w" "$@"; done; go inherit "$@"
