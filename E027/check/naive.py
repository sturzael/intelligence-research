"""Plain check of one algorithm, straight from the definitions in Model.lean. Every machine, every heard set, no counting tricks.
An algorithm is a list of phases that repeats. Shares are written over d."""
from itertools import product
ANY, MIN, MOST, ALL = 'any', 'min', 'most', 'all'

def gives(d, n, G, r):                       # G = (need, pred); r = (heard false, heard true). Returns the set of things the machine may write
    need, pred = G
    if not need * n < d * (r[0] + r[1]): return {None}
    if pred == ANY: out = {v for v in (0, 1) if r[v]}
    elif pred == ALL: out = {v for v in (0, 1) if r[1 - v] == 0}
    elif pred == MIN: out = {0} if r[0] else {1}
    else: out = {1} if r[0] < r[1] else {0}
    return out or {None}

def heardsets(d, n, net):                    # net = (hear or None, same)
    for S in product((0, 1), repeat=n):
        if net[0] is None or net[0] * n < d * sum(S): yield S

def rounds(d, n, net, Gs, x):
    """All results of one round that sends field x and fills one field per guard in Gs. Yields tuples (one per machine) of tuples (one per guard)."""
    menus = []
    for S in heardsets(d, n, net):
        r = [sum(1 for q in range(n) if S[q] and x[q] == v) for v in (0, 1)]
        menus.append(frozenset(product(*[gives(d, n, G, r) for G in Gs])))
    menus = set(menus) if net[1] else {frozenset().union(*menus)}
    seen = set()
    for m in menus:
        for y in product(m, repeat=n):
            if y not in seen: seen.add(y); yield y

def path(d, n, P, x):                        # P = list of (net, guard); all values the last field can take
    xs = {x}
    for net, G in P: xs = {tuple(u[0] for u in y) for z in xs for y in rounds(d, n, net, [G], z)}
    return xs

def phase(d, n, ph, inp):
    """All pairs (new inputs, decisions of this phase). ph = (stem, kind, ...)"""
    blank = (None,) * n
    for w in path(d, n, ph[0], inp):
        if ph[1] == 'apart':
            I = path(d, n, ph[2], w) if ph[2] else {blank}; D = path(d, n, ph[3], w) if ph[3] else {blank}
            for i in I:
                for c in D: yield i, c
        else:
            _, _, net, G, H, a, b = ph
            for yz in rounds(d, n, net, [G, H], w):
                y, z = tuple(u[0] for u in yz), tuple(u[1] for u in yz)
                for i in path(d, n, a, y) if a else {y}:
                    for c in path(d, n, b, z) if b else {z}: yield i, c

def check(d, n, alg):
    """(can two machines decide differently?, can some machine never decide?)"""
    step = [{} for _ in alg]
    for k, ph in enumerate(alg):
        for inp in product((0, 1), repeat=n):
            out = set()
            for i, c in phase(d, n, ph, inp):
                out.add((tuple(o if u is None else u for o, u in zip(inp, i)), tuple(u is None for u in c), 0 in c, 1 in c))
            step[k][inp] = out
    todo = [(0, inp, False, False) for inp in product((0, 1), repeat=n)]; seen = set(todo); differ = False
    while todo:
        k, inp, a, b = todo.pop()
        for new, _, x, y in step[k][inp]:
            s = ((k + 1) % len(alg), new, a or x, b or y)
            if s[2] and s[3]: differ = True
            if s not in seen: seen.add(s); todo.append(s)
    hang = False
    for p in range(n):                       # states from which machine p can stay undecided for ever
        alive = {(k, inp) for k in range(len(alg)) for inp in product((0, 1), repeat=n)}
        while True:
            keep = {(k, inp) for k, inp in alive if any(und[p] and ((k + 1) % len(alg), new) in alive for new, und, _, _ in step[k][inp])}
            if keep == alive: break
            alive = keep
        hang |= any(k == 0 for k, _ in alive)
    return differ, hang

NO, HEAR, SAME, BOTH = (None, False), (1, False), (None, True), (1, True)
A0, A1, M1, L1 = (0, ANY), (1, ANY), (1, MIN), (1, ALL)
# d = 2. Three phases that repeat.
X1 = ([], 'fork', HEAR, M1, L1, [], [(HEAR, A0)])            # inp := (1/2,min), vote := (1/2,all=) ; then vote decides with (0,any)
X  = ([(NO, A0)], 'apart', [(SAME, A0)], [(HEAR, A0)])       # w := (0,any), nothing promised ; w -> inp with everybody hearing the same ; w -> dec
Y  = ([], 'apart', [], [(HEAR, M1), (HEAR, L1)])             # vote := (1/2,min) ; dec := (1/2,all=)
if __name__ == '__main__':
    import sys, time
    for n in map(int, sys.argv[1:] or (1, 2, 3, 4)):
        t = time.time(); print(n, 'machines: can disagree %s, can hang %s' % check(2, n, [X1, X, Y]), f'({time.time() - t:.1f}s)', flush=True)
