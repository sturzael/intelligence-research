"""Separate plain check (every machine, every heard set) of algorithms printed by bw.cpp. Reads lines such as
ir=1 (one:0 two:1min) (one:1 two:-) global 0 - | 0S 1 ...   usage: chk_wide.py d n  < lines     prints: can disagree (decision set once), can wait for ever"""
import sys, re
from itertools import product
d, n = int(sys.argv[1]), int(sys.argv[2])
def parse(s):
    ir = int(re.search(r'ir=(\d+)', s).group(1)); g = []
    for u, m in re.findall(r'\(one:(-|\d+) two:(-|\d+(?:min|most))\)', s):
        k = re.match(r'(\d+)(min|most)', m); g.append((None if u == '-' else int(u), (int(k.group(1)), k.group(2)) if k else None))
    nets = [[(None if x.startswith('-') else int(re.match(r'\d+', x).group()), x.endswith('S')) for x in part.split()] for part in re.split(r'global|\|', re.sub(r'( first failure| waits| fails| disagreement).*', '', s))[1:]]
    return ir, g, nets
def out(g, vals):
    vals = [v for v in vals if v is not None]
    if not vals: return None
    if len(set(vals)) == 1: return vals[0] if g[0] is not None and len(vals) * d > g[0] * n else None
    if g[1] is None or not len(vals) * d > g[1][0] * n: return None
    return 0 if g[1][1] == 'min' or vals.count(1) <= vals.count(0) else 1
def rnd(g, net, x):
    menu = {}
    for S in product((0, 1), repeat=n):
        if net[0] is None or sum(S) * d > net[0] * n: menu[S] = out(g, [x[q] for q in range(n) if S[q]])
    vals = set(menu.values())
    return {(v,) * n for v in vals} if net[1] else set(product(vals, repeat=n))
def path(gs, nets, x):
    xs = {x}
    for g, w in zip(gs, nets): xs = {y for z in xs for y in rnd(g, w, z)}
    return xs
for line in sys.stdin:
    if 'ir=' not in line: continue
    ir, g, nets = parse(line); memo = {}
    def step(j, x):
        if (j, x) not in memo:
            memo[j, x] = {(tuple(o if u is None else u for o, u in zip(x, a)), c) for a in path(g[:ir], nets[j][:ir], x) for c in path(g[ir:], nets[j][ir:], a)}
        return memo[j, x]
    S = list(product((0, 1), repeat=n)); J = len(nets) - 1
    todo = [(0, x, (None,) * n) for x in S]; seen = set(todo); dis = False
    while todo and not dis:
        j, x, dec = todo.pop()
        for k, w in ((j, 0),) + (((j + 1, j + 1),) if j < J else ()):
            for new, c in step(w, x):
                e = tuple(a if a is not None else b for a, b in zip(dec, c))
                if 0 in e and 1 in e: dis = True
                if (k, new, e) not in seen: seen.add((k, new, e)); todo.append((k, new, e))
    stay = lambda w, x, good: any(c[0] is None and new in good for new, c in step(w, x))
    good = set(S)
    while True:
        k = {x for x in good if stay(0, x, good)}
        if k == good: break
        good = k
    for j in range(J, 0, -1):
        good = {x for x in S if stay(j, x, good)}
        while True:
            k = good | {x for x in S if stay(0, x, good)}
            if k == good: break
            good = k
    print('n=%d disagree=%s wait=%s  %s' % (n, dis, bool(good), line.strip()), flush=True)
