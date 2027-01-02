"""The algorithms printed in the paper and the thesis, run with their own communication predicates (up to K unpromised phases in front of the good ones).
Fast program at several sizes; the naive program as a check at 2 and 3 machines. Output: (two decide differently, one never decides)."""
import subprocess, sys
import crosscheck2 as c2
from crosscheck import parse
# each entry: d, mode, chain, unpromised phases, good phases
A = {
 'Paxos, 3 rounds (thesis Fig. 6.5)': (2, 'ts+lead', 'any0,any1,mts1,all1', ['C-:mts1 J B-:any0,any0 I[.] D[A-:any1]'], ['C1:mts1 J Bl:any0,any0 I[.] D[A1:any1]']),
 'Paxos, 4 rounds (CAV Fig. 3)': (2, 'ts+lead', 'any0,any1,mts1,all1', ['C-:mts1 J B-:any0,any0 I[.] D[C-:any1 B-:any0]'], ['C1:mts1 J Bl:any0,any0 I[.] D[C1:any1 Bl:any0]']),
 'New algorithm of MSB15 (thesis 6.2)': (2, 'ts', 'any0,any1,mts1,all1', ['A-:mts1 J A-:all1,all1 I[.] D[A-:any1]'], ['A1s:mts1 J A1:all1,all1 I[.] D[A1:any1]']),
 'Ben-Or (thesis Fig. 6.6)': (2, 'rand', 'any0,any1,min1,all1', [], ['A1:all1 J A1:any0,all1 I[!] D[.]', 'A1:all1 J A1:any0,all1 I[.] D[.]']),
 'One Third Rule (thesis Fig. 6.3)': (3, 'core', 'any0,any1,any2,mst2,all2', ['J A-:mst2,all2 I[.] D[.]'], ['J A2s:mst2,all2 I[.] D[.]', 'J A-:mst2,all2 I[.] D[.]', 'J A2:mst2,all2 I[.] D[.]']),
 'BROKEN Paxos: any input instead of the latest': (2, 'lead', 'any0,any1,min1,all1', ['C-:any1 J B-:any0,any0 I[.] D[A-:any1]'], ['C1:any1 J Bl:any0,any0 I[.] D[A1:any1]']),
 'BROKEN Paxos: vote share 0 instead of 1/2': (2, 'ts+lead', 'any0,any1,mts1,all1', ['C-:mts1 J B-:any0,any0 I[.] D[A-:any0]'], ['C1:mts1 J Bl:any0,any0 I[.] D[A1:any0]']),
}
for name, (d, mode, ch, bad, good) in A.items():
    print(name)
    for K in ([0] if not bad else [0, 2, 4]):
        w = [bad * K + good]; row = []
        for n in (1, 2, 3, 4, 5, 6, 7, 8): r = c2.fast('./search', d, d + 1, n, mode, ch, w)[0]; row.append(f'{n}:{r[2]}{r[3]}')
        s = f'  {K} unpromised phases first. machines:(differ)(hang)  ' + ' '.join(row)
        c2.BUDGET = 30000000
        if K <= 2: s += '   naive ' + ' '.join(f'{n}:{"%d%d" % x[0] if x and x[0] else "?"}' for n in (2, 3) for x in [c2.naive(d, n, mode, [[parse(p) for p in w[0]]], tmo=60)])
        print(s, flush=True)
