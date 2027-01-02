#!/bin/bash
# Do slow.cpp and literal.py give the same answers? Same random algorithms for both.
cd "$(dirname "$0")"; mkdir -p out; T=$(mktemp -d) || exit 1
one() { # SEED COUNT D STAMPED NMAX
  ./slow list $1 $2 $3 $4 50 > "$T/l"; ./slow read $3 $4 $5 < "$T/l" | sed 's/.*| //' > "$T/a"; python3 literal.py $3 $4 $5 < "$T/l" > "$T/b"
  cmp -s "$T/a" "$T/b" && echo "d=$3 stamped=$4 n=1..$5: $(wc -l < "$T/b") algorithms, same answers ($(grep -c 1[01] "$T/b") lines not all 00)" || echo "d=$3 stamped=$4 n=1..$5: DIFFERENT"
}
for d in 1 2 3; do for s in 0 1; do one 5 500 $d $s 2; one 6 40 $d $s 3; done; done
