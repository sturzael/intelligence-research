"""Algorithms with a leader that solve consensus with d+1 machines, with 2d+1 and with every n >= d tried, but NOT with fewer than d machines.
So neither cutoff covers "every n > 0" once a convergecast round may be followed by a guard with a positive share.
Output per size: (two decide differently)(one never decides). Fast program for 1..10 machines, naive program (every machine, every heard set) as far as it gets."""
import sys
import crosscheck2 as c2
from crosscheck import parse
L = [
 ('leaders only, d=3', 3, 'lead', 'any0,any1,any2,mst2,all2', ['A-:any0 P I[A-:any1] D[C-:any0 A-:any1]', 'A2s:mst2 P I[A1:any0] D[A1:any0]']),
 ('leaders only, d=3: phase Z, then the One Third Rule with its own promises', 3, 'lead', 'any0,any1,any2,mst2,all2', ['P I[-] D[C-:any0 A-:any1]', 'J A2s:mst2,all2 I[.] D[.]', 'J A2:mst2,all2 I[.] D[.]']),
 ('the One Third Rule alone, for comparison', 3, 'lead', 'any0,any1,any2,mst2,all2', ['J A2s:mst2,all2 I[.] D[.]', 'J A2:mst2,all2 I[.] D[.]']),
 ('leaders and timestamps, d=3', 3, 'ts+lead', 'any0,any1,mts1,mts2,all2', ['A1:mts1 P I[Bl:any0] D[C-:any0 A-:any1]', 'A1:mts1 P I[A-:any1] D[A1:any0]']),
 ('leaders and randomness, d=2', 2, 'rand+lead', 'any0,any1,min1,all1', ['A1s:min1 P I[C-:any0 A-s:all1] D[A1:all1]', 'A1s:min1 P I[A1s:all1] D[C-:any0 A-:all1]']),
]
for name, d, mode, ch, w in L:
    print(name); [print('    ' + p) for p in w]
    print('   fast : ' + ' '.join(f'{n}:{r[2]}{r[3]}' for n in range(1, 11) for r in c2.fast('./search', d, d + 1, n, mode, ch, [w])))
    c2.BUDGET = 2000000000; row = []
    for n in range(1, int(sys.argv[1]) + 1):
        x = c2.naive(d, n, mode, [[parse(p) for p in w]], tmo=float(sys.argv[2])); row.append(f'{n}:' + ('%d%d' % x[0] if x and x[0] else 'too slow'))
    print('   naive: ' + ' '.join(row), flush=True)
