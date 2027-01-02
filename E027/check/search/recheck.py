"""Independent second half of the search. Takes the explicit phases of the closed set (dump), gets their relations at both sizes from brute (machine by machine, no counting code),
and walks all sequences of phases with plain Python sets: no pruning, no dominance, no bit tricks. Usage: recheck.py mode d m n [count2]
With count2 the relations come from count2.py (the separately written counting code) instead, which reaches sizes that brute cannot."""
import subprocess, sys
mode, d, m, n = sys.argv[1], *map(int, sys.argv[2:5])
txt = subprocess.run(['bin/dump', mode, str(d), str(m), str(n)], capture_output=True, text=True, check=True).stdout.splitlines()
orders = []
for l in txt:
    if l.startswith('ORDER'): orders.append((l, []))
    else: orders[-1][1].append(l[6:])
def rels(size, phases):
    if len(sys.argv) > 5:
        import count2; from witness import parse; Z = count2.Size(d, size); R = []; bits = lambda W: sum(1 << v for v in W)
        for p in phases: D, U = Z.phase(parse([1] + list(map(int, p.split())))[0]); R.append(({s: [(bits(W), t) for t, W in D[s]] for s in D}, {(s, u): U.get((s, u), ()) for s in range(size + 1) for u in (0, 1)}))
        return R
    out = subprocess.run(['bin/brute'], input='\n'.join(f'{d} {size} 1 {p}' for p in phases), capture_output=True, text=True, check=True).stdout.splitlines(); N = size + 1; R = []
    for l in out:
        v = [int(x, 16) for x in l.split(' | ')[1].split()]; D = {}; U = {}
        for s in range(N):
            D[s] = [(W, t) for W in range(4) for t in range(N) if v[3 * s] >> (W * N + t) & 1]
            for u in (0, 1): U[s, u] = [(t, w) for w in (0, 1) for t in range(N) if v[3 * s + 1 + u] >> (w * N + t) & 1]
        R.append((D, U))
    return R
def startD(k): return frozenset((s, 0) for s in range(k + 1))
def startU(k): return frozenset((s, u) for s in range(k + 1) for u in (0, 1) if u <= s and s - u <= k - 1)
def imD(S, D): return frozenset((t, V | W) for s, V in S for W, t in D[s])
def imU(S, U): return frozenset(y for x in S for y in U[x])
for name, phases in orders:
    A, B = rels(m, phases), rels(n, phases); needU = mode != 'agree'
    def start(): return (startD(m) if mode != 'term' else None, startU(m) if needU else None, startD(n) if not needU else None, startU(n) if needU else None)
    todo = [start()]; seen = {todo[0]: None}; hit = None; steps = 0
    while todo and hit is None:
        st = todo.pop()
        for (Da, Ua), (Db, Ub) in zip(A, B):
            steps += 1
            x = (st[0] is not None and imD(st[0], Da) or None, imU(st[1], Ua) if needU else None, imD(st[2], Db) if not needU else None, imU(st[3], Ub) if needU else None)
            if x[0] is not None and any(V == 3 for _, V in x[0]): continue            # the small system disagrees: useless
            if needU and not x[3]: continue                                            # the large system cannot hang any more
            if x in seen: continue
            seen[x] = st
            if (not needU and any(V == 3 for _, V in x[2])) or (needU and not x[1]): hit = x; break
            todo.append(x)
    print(f'{mode} d={d} m={m} n={n} {name}: {len(phases)} phases, {len(seen)} different states, {steps} steps: {"BROKEN" if hit else "complete, nothing found"}', flush=True)
