"""The whole search done a second time in plain Python (no code shared with the C++ program, no pruning): close the sets of stems and paths, build every phase behaviour for both sizes at once,
compare the resulting SET of behaviours with the set the C++ program keeps when it prunes nothing (bin/dump, evaluated by count2.py), then walk all sequences of phases. Usage: phases_check.py mode d m n"""
import subprocess, sys, time
from functools import lru_cache
import count2
from witness import parse
mode, d, m, n = sys.argv[1], *map(int, sys.argv[2:5]); K = (m, n); S = [count2.Size(d, k) for k in K]; N0 = 2
P = ['any', 'min', 'most', 'all']; t0 = time.time()
LEV = {'agree': ((0, 1, 2, 3), (0, 1, 2, 3)), 'cons': ((0, 1, 2, 3, 4), (4,)), 'term': ((4,), (4,))}[mode]      # levels: 0 nothing asked, 1 somebody decides 0, 2 decides 1, 3 both, 4 machine p decides nothing
def fits(on, h, G): need, p = G; return need < d and (need or p == 'any') and (p != 'most' or need % 2 == 0) and (p not in ('min', 'most') or on) and (h is None or (h < d and need in (0, h)))
le = lambda g, h: g[0] <= h[0] and (g[1] == 'any' or g[1] == h[1] or h[1] == 'all')
G = [(k, p) for k in range(d) for p in P if fits(True, None, (k, p))]; ok = [frozenset()]
for g in G: ok += [s | {g} for s in ok if all(le(g, h) or le(h, g) for h in s)]
orders = [s for s in ok if not any(s < t for t in ok)]
C = [[(a, b, k - a - b) for a in range(k + 1) for b in range(k + 1 - a)] for k in K]; ix = [{c: i for i, c in enumerate(c_)} for c_ in C]
mset = lambda M: sum(1 << v for v in M)                                     # a menu as a number 1..7 (bit 4 = nothing)
SUB = {M: sum(1 << s for s in range(1, 8) if s & ~M == 0) for M in range(1, 8)}
down = lambda menus: __import__('functools').reduce(lambda a, b: a | b, (SUB[M] for M in menus), 0)   # a family of menus as an 8-bit number, closed under smaller menus
FIELDS = [[0] + [sum(1 << ix[i][z] for z in S[i].fields(frozenset((v,) for v in range(3) if M >> v & 1))) for M in range(1, 8)] for i in (0, 1)]
bits = lambda x: [i for i in range(x.bit_length()) if x >> i & 1]
MAXM = [[M for M in range(1, 8) if F >> M & 1 and not any(F >> Q & 1 and M != Q and M & ~Q == 0 for Q in range(1, 8))] for F in range(256)]
@lru_cache(None)
def reach(i, F): o = 0; [o := o | FIELDS[i][M] for M in MAXM[F]]; return o
def levels(i, F): return sum(1 << l for l, y in enumerate((True, F >> 1 & 1, F >> 2 & 1, F >> 3 & 1 and K[i] >= 2, F >> 4 & 1)) if y and l in LEV[i])
@lru_cache(None)
def upd(i, o, M):                                                            # menu M for the new input -> (bits new ones), and for p with old input u: bits w * (k+1) + new ones
    k = K[i]; vals = [v for v in range(3) if M >> v & 1]; s = lambda ones, zeros: {a[0] + b[0] for a in S[i].sums(frozenset((1 if v == N0 else v,) for v in vals), ones) for b in S[i].sums(frozenset((0 if v == N0 else v,) for v in vals), zeros)}
    U = [0, 0]
    for u in (0, 1):
        if u <= o and o - u <= k - 1:
            for r in s(o - u, k - 1 - o + u):
                for v in vals: w = u if v == N0 else v; U[u] |= 1 << (w * (k + 1) + r + w)
    return sum(1 << t for t in s(o, k - o)), U[0], U[1]
@lru_cache(None)
def rel(i, o, T):                                                            # T: for each level, a family of menus (8 bits per level) -> relation row for old input o
    k = K[i]; D = U0 = U1 = 0
    for l in LEV[i]:
        for M in MAXM[T >> 8 * l & 255]:
            a, b, c = upd(i, o, M)
            if l < 4: D |= a << (l * (k + 1))
            else: U0 |= b; U1 |= c
    return D, U0, U1
def behaviours(O):
    nets = [(h, s) for h in [None, *range(d)] for s in (False, True)]; R = {on: [((h, s), g) for h, s in nets for g in sorted(O) if fits(on, h, g)] for on in (False, True)}
    fam = {r: [[down(mset(v for (v,) in t) for t in S[i].menus(x, r[0], [r[1]])) for x in C[i]] for i in (0, 1)] for r in R[False]}
    fin = {r: [[down(mset(v for (v,) in t) for t in S[i].menus((K[i] - o, o, 0), r[0], [r[1]])) for o in range(K[i] + 1)] for i in (0, 1)] for r in R[True]}
    def close(first, grow, key):
        seen = {}; todo = []
        for f in first:
            if key(f) not in seen: seen[key(f)] = f; todo.append(f)
        for f in todo:
            for g in grow(f):
                if key(g) not in seen: seen[key(g)] = g; todo.append(g)
        return list(seen.values())
    tup = lambda f: (tuple(f[0]), tuple(f[1])); orx = lambda f, mask: __import__('functools').reduce(lambda a, z: a | f[z], bits(mask), 0)
    front = lambda f: ([[orx(f[i], reach(i, F)) for F in fam[r][i]] for i in (0, 1)] for r in R[False])
    behind = lambda f: ([[orx(fam[r][i], reach(i, F)) for F in f[i]] for i in (0, 1)] for r in R[False])
    first = lambda f: ([[orx(f[i], reach(i, F)) for F in fin[r][i]] for i in (0, 1)] for r in R[True])              # a round on the inputs in front of a later path
    lv = lambda f: tuple(tuple(levels(i, F) for F in f[i]) for i in (0, 1))
    A = close(fam.values(), front, tup); B = close(fam.values(), front, lv); ST = close(fin.values(), behind, tup)
    AI = {tup(f): f for g in A for f in first(g)}; AI.update({tup(f): f for f in fin.values()}); BI = {lv(f) for g in B for f in first(g)} | {lv(f) for f in fin.values()}
    none = [[16] * len(C[i]) for i in (0, 1)]; BL = [lv(f) for f in B]; free = lambda c: tuple(tuple((1 | 16) & sum(1 << l for l in LEV[i]) for _ in range(c(i))) for i in (0, 1))
    out = set(); put = lambda T: out.add(tuple(rel(i, o, T[i][o]) for i in (0, 1) for o in range(K[i] + 1))); cross = lambda F, L: sum(F << 8 * l for l in range(5) if L >> l & 1)
    for a in [[[16] * (K[i] + 1) for i in (0, 1)]] + list(AI.values()):                                             # apart, straight from the inputs
        for b in [free(lambda i: K[i] + 1)] + list(BI): put([[cross(F, L) for F, L in zip(a[i], b[i])] for i in (0, 1)])
    later = set()                                                                                                   # [size][field] -> T, for everything that follows a stem
    for a in [none] + A:
        for b in [free(lambda i: len(C[i]))] + BL: later.add(tuple(tuple(cross(F, L) for F, L in zip(a[i], b[i])) for i in (0, 1)))
    def joint(on):                                                                                                  # the different forks: for each source field the set of joint menus
        res = {}
        for h, s in nets:
            for g in sorted(O):
                for q in sorted(O):
                    if fits(on, h, g) and fits(on, h, q):
                        src = [[(K[i] - o, o, 0) for o in range(K[i] + 1)] if on else C[i] for i in (0, 1)]
                        res[tuple(tuple(frozenset(S[i].menus(x, (h, s), [g, q])) for x in src[i]) for i in (0, 1))] = 1
        return list(res)
    @lru_cache(None)
    def pairs(i, J):                                                                                                # both fields travel on, or the second one is the decision: y -> bits of the possible z
        by = {}
        for t in S[i].sums(frozenset((int(y == 0), int(y == 1), int(y == N0), int(z == 0), int(z == 1), int(z == N0)) for y, z in J), K[i]): by[ix[i][t[:3]]] = by.get(ix[i][t[:3]], 0) | 1 << ix[i][t[3:]]
        return tuple(by.items())
    DZ = [[sum(1 << l for l, y in enumerate((True, z[0] > 0, z[1] > 0, z[0] > 0 and z[1] > 0, z[2] > 0)) if y and l in LEV[i]) for z in C[i]] for i in (0, 1)]   # the field z is the decision itself
    BZ = [tuple(tuple(f) for f in DZ)] + BL; BM = [[[sum(1 << z for z, L in enumerate(b[i]) if L >> l & 1) for l in range(5)] for i in (0, 1)] for b in BZ]
    def forkT(js, size, a, bm):                                                                                     # js: for each source field the joint menus
        o = []
        for Js in js:
            T = 0
            for J in Js:
                for y, zs in pairs(size, J):
                    for l in LEV[size]:
                        if zs & bm[size][l]: T |= a[size][y] << 8 * l
            o.append(T)
        return tuple(o)
    for f in joint(True):
        for a in A:
            for bm in BM: put([forkT(f[i], i, a, bm) for i in (0, 1)])
    for f in joint(False):
        for a in A:
            for bm in BM: later.add(tuple(forkT(f[i], i, a, bm) for i in (0, 1)))
    laterM = {tuple(tuple(__import__('functools').reduce(lambda p, x: p | T[i][x], bits(FIELDS[i][M]), 0) if M else 0 for M in range(8)) for i in (0, 1)) for T in later}
    stemset = {tup(f) for f in ST}
    for T in laterM:
        for st in stemset: put([[__import__('functools').reduce(lambda p, M: p | T[i][M], MAXM[F], 0) for F in st[i]] for i in (0, 1)])
    # the fork writes the input itself
    @lru_cache(None)
    def direct(i, J, o):                                                                                            # (new ones -> bits z), and for p: u -> {(w, new ones): (bits z, bits z with p's own z = nothing)}
        k = K[i]; vec = {u: frozenset((u if y == N0 else y, int(z == 0), int(z == 1), int(z == N0)) for y, z in J) for u in (0, 1)}; add = lambda p, q: tuple(x + y for x, y in zip(p, q)); zero = {(0, 0, 0, 0)}
        mix = lambda k1, k0: {add(p, q) for p in (S[i].sums(vec[1], k1) if k1 else zero) for q in (S[i].sums(vec[0], k0) if k0 else zero)}; D = {}; U = ({}, {})
        for t in mix(o, k - o): D[t[0]] = D.get(t[0], 0) | 1 << ix[i][t[1:]]
        for u in (0, 1):
            if u <= o and o - u <= k - 1:
                for t in mix(o - u, k - 1 - o + u):
                    for y, z in J:
                        w = u if y == N0 else y; c = [t[1], t[2], t[3]]; c[z] += 1; e = U[u].setdefault(w * (k + 1) + t[0] + w, [0, 0]); e[0] |= 1 << ix[i][tuple(c)]
                        if z == N0: e[1] = 1
        return D, U
    @lru_cache(None)
    def row(i, Js, o, q):                                                                                           # q = number of the path to the decision, 0 = none
        k = K[i]; D = 0; U = [0, 0]; bm = BM[q][i]
        for J in Js:
            d_, u_ = direct(i, J, o)
            for t, zs in d_.items():
                for l in range(4):
                    if l in LEV[i] and zs & bm[l]: D |= 1 << (l * (k + 1) + t)
            if 4 in LEV[i]:
                for u in (0, 1):
                    for key, (zs, own) in u_[u].items():
                        if (own if q == 0 else zs & bm[4]): U[u] |= 1 << key
        return D, U[0], U[1]
    orr = lambda p, q: (p[0] | q[0], p[1] | q[1], p[2] | q[2])
    for f in joint(True):
        for q in range(len(BM)): out.add(tuple(row(i, f[i][o], o, q) for i in (0, 1) for o in range(K[i] + 1)))
    dl = set()
    for f in joint(False):
        for q in range(len(BM)): dl.add(tuple(tuple(tuple(__import__('functools').reduce(orr, (row(i, f[i][x], o, q) for x in bits(FIELDS[i][M])), (0, 0, 0)) if M else (0, 0, 0) for M in range(8)) for o in range(K[i] + 1)) for i in (0, 1)))
    for T in dl:
        for st in stemset: out.add(tuple(__import__('functools').reduce(orr, (T[i][o][M] for M in MAXM[st[i][o]]), (0, 0, 0)) for i in (0, 1) for o in range(K[i] + 1)))
    return out
def theirs(lines):
    out = set()
    for l in lines:
        key = []
        for i in (0, 1):
            k = K[i]; D, U = S[i].phase(parse([1] + list(map(int, l.split())))[0])
            for o in range(k + 1): key.append((sum({1 << (sum(1 << v for v in W) * (k + 1) + t) for t, W in D[o]}) if 0 in LEV[i] else 0, *((sum({1 << (w * (k + 1) + t) for t, w in U.get((o, u), ())}) if 4 in LEV[i] else 0) for u in (0, 1))))
        out.add(tuple(key))
    return out
def walk(beh):
    """all sequences of phases: is a fault of size n that size m does not show reachable?"""
    beh = [[[key[o] for o in range(K[0] + 1)], [key[K[0] + 1 + o] for o in range(K[1] + 1)]] for key in beh]; full = [(1 << k + 1) - 1 for k in K]
    def imD(i, D, R):
        o = 0
        for b in bits(D):
            W, s = divmod(b, K[i] + 1); r = R[i][s][0]
            for V in range(4): o |= (r >> V * (K[i] + 1) & full[i]) << (W | V) * (K[i] + 1)
        return o
    def imU(i, U, R):
        o = 0
        for b in bits(U): u, s = divmod(b, K[i] + 1); o |= R[i][s][1 + u]
        return o
    both = lambda i, D: D >> 3 * (K[i] + 1); allU = lambda i: sum(1 << u * (K[i] + 1) + s for s in range(K[i] + 1) for u in (0, 1) if u <= s and s - u <= K[i] - 1)
    imD, imU = lru_cache(None)(lambda i, D, e, f=imD: f(i, D, beh[e])), lru_cache(None)(lambda i, U, e, f=imU: f(i, U, beh[e]))
    start = (full[0] if mode != 'term' else 0, allU(0) if mode != 'agree' else 0, full[1] if mode == 'agree' else 0, allU(1) if mode != 'agree' else 0); seen = {start}; todo = [start]
    while todo:
        st = todo.pop()
        for e in range(len(beh)):
            x = (imD(0, st[0], e), imU(0, st[1], e), imD(1, st[2], e), imU(1, st[3], e))
            if both(0, x[0]) or (mode != 'agree' and not x[3]) or x in seen: continue
            if both(1, x[2]) or (mode != 'agree' and not x[1]): return len(seen), 'BROKEN'
            seen.add(x); todo.append(x)
    return len(seen), 'complete, nothing found'
groups = []
for l in subprocess.run(['bin/dump', mode, str(d), str(m), str(n)], capture_output=True, text=True, check=True).stdout.splitlines():
    if l.startswith('ORDER'): groups.append((l, frozenset((int(g[0]), g[1:]) for g in l.split()[2:]), []))
    else: groups[-1][2].append(l[6:])
assert {g[1] for g in groups} == set(orders)
for name, O, lines in groups:
    a, b = behaviours(O), theirs(lines); states, result = walk(a)
    print(f'{mode} d={d} m={m} n={n} {name}: {len(a)} different phase behaviours built here, {len(b)} kept by the C++ program ({len(lines)} phases), only here {len(a - b)}, only there {len(b - a)}: {"SAME SET" if a == b else "DIFFERENT"}. all sequences of them: {states} states, {result}; {time.time() - t0:.0f}s', flush=True)
