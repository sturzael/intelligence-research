#!/bin/bash
# Algorithms whose answer is known from Lean (Paxos.lean, LLimits.lean). Per number of machines: first digit = two can decide differently, second = somebody may never decide.
cd "$(dirname "$0")"
b() { echo "S 2 $3 0 0 $1 0 F 1 -1 0 $4 0 0 0 0 - L 0 $3 0 0 $2 0 ;"; } # ballot q k hear lead
echo "d=2 Paxos, two bad phases, a good one, a bad one. Paxos.lean: 00 everywhere"; echo "$(b 1 1 -1 0) $(b 1 1 -1 0) $(b 1 1 1 1) $(b 1 1 -1 0)" | ./slow read 2 1 5
echo "d=2 the same without timestamps (no_times_break): disagrees from 3 on";            echo "$(b 1 1 -1 0) $(b 1 1 1 1)" | ./slow read 2 0 5
echo "d=2 hasty: decides on one vote (hasty_exactly): right for 1, 2, wrong from 3 on";  echo "$(b 1 0 -1 0) $(b 1 0 1 1)" | ./slow read 2 1 5
echo "d=3 hasty: right for 1, 2, 3, wrong from 4 on";                                    echo "$(b 2 0 -1 0) $(b 2 0 2 1)" | ./slow read 3 1 5
echo "d=3 murmur (small_exactly), with and without timestamps: wrong for 2 only"; for s in 0 1; do p=$((1-s)); echo "A - M 2 -1 0 0 0 0 L 0 -1 0 0 1 0 ; A L 0 2 1 0 2 $p - ; A - L 0 2 0 0 2 $p ;" | ./slow read 3 $s 5; done
echo "d=4 murmur: wrong for 2 and 3 only"; echo "A - M 2 -1 0 0 0 0 L 0 -1 0 0 1 0 ; A L 0 3 1 0 3 0 - ; A - L 0 3 0 0 3 0 ;" | ./slow read 4 1 5
echo "d=3 strict, three phases (strict_exactly): right for 1, 2, 3, wrong from 4 on"; echo "A - L 0 2 0 0 2 3 ; A L 0 2 0 0 2 1 - ; A - L 0 2 0 0 2 3 ;" | ./slow read 3 0 5
echo "d=2 cycle, its three phases (cycle_exactly, cycle_disagrees): hangs from 5 on, disagrees from 3 on"; echo "F 0 1 0 0 1 1 1 3 - L 0 1 0 0 0 0 ; F 0 -1 0 0 1 0 1 0 L 0 -1 1 0 0 0 L 0 1 0 0 0 0 ; A - M 0 1 0 0 1 1 L 0 1 0 0 1 3 ;" | ./slow read 2 0 6
