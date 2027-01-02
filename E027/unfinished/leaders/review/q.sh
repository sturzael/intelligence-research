#!/bin/bash
# runs the jobs of a file one after another with low priority, each for at most $2 seconds (default 90)
echo 19 > /proc/self/autogroup
while IFS= read -r line; do [ -z "$line" ] && continue; echo "\$ $line"; s=$(date +%s); timeout ${2:-90} bash -c "$line" 2>&1; r=$?; echo "  (exit $r, $(( $(date +%s) - s )) s)"; done < "$1"
echo QUEUE DONE
