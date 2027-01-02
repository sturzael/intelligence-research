"""Slow reference simulator for the FULL language (leaders, timestamps, randomness), written straight from thesis 6.1.3, 6.1.4.
Every machine, every heard set, every leader. No counting tricks. Used to validate the fast program and to replay counterexamples.

A phase is a list of rounds in time order. A round is a dict:
  send : name of the field that is sent ('inp' or another name)
  cp   : 'all' (everybody to everybody), 'cast' (only the leader sends), 'conv' (everybody sends to the leader only)
  hear : None or c. cp 'all': everybody hears more than c/d of all machines (phi_th). cp 'conv': the leader does (phi_lr).
  ls   : cp 'cast' only. True: everybody hears the leader (phi_ls)
  same : True: all machines hear the same machines (phi_uf)
  lucky: True: label lambda, all failed input updates draw the bit Lt(t0, t1)
  upd  : list of (field, need, pred), threshold = need/d, pred in any, min, smor, all, maxts
"""
from itertools import product

def outs(d, n, need, pred, msgs, ties_any=False):
    """Values a machine may take after receiving msgs (values that are not blank). Empty set means the update fails."""
    if not need * n < d * len(msgs): return set()
    if pred == 'maxts':                       # msgs are (time, value)
        t = max(m[0] for m in msgs); top = {m[1] for m in msgs if m[0] == t}
        return top if ties_any else {min(top)}
    if pred == 'any': return set(msgs)
    if pred == 'all': return set(msgs) if len(set(msgs)) == 1 else set()
    if pred == 'min': return {min(msgs)}
    if pred == 'smor':
        c = {v: msgs.count(v) for v in set(msgs)}; m = max(c.values()); return {min(v for v in c if c[v] == m)}
    raise ValueError(pred)

def slot(d, n, c): return -(-d * c // n)      # ceil(d c / n); slot > k iff c > k n / d

def round_results(d, n, rd, st, ldr, now, mode, Lt, ties_any):
    """st: dict field -> tuple of values. Yields all successor dicts (only for the fields updated) as tuples of (field, tuple, updates)."""
    ts = mode == 'ts'
    x = st[rd['send']]; cp = rd['cp']; isin = rd['send'] == 'inp'
    subsets = list(product((0, 1), repeat=n))
    def tiles(p, S):
        """All joint local updates of machine p when it hears S: tuples with one entry per instruction, None = failed."""
        if cp == 'conv' and p != ldr: return {(None,) * len(rd['upd'])}
        if cp == 'cast': got = [x[ldr]] if S[ldr] else []
        else: got = [x[q] for q in range(n) if S[q]]
        msgs = [m for m in got if m is not None]
        return set(product(*[(outs(d, n, need, pred, msgs, ties_any) or {None}) for _, need, pred in rd['upd']]))
    def okset(p, S):
        if cp == 'all' and rd.get('hear') is not None: return rd['hear'] * n < d * sum(S)
        if cp == 'conv' and rd.get('hear') is not None and p == ldr: return rd['hear'] * n < d * sum(S)
        if cp == 'cast' and rd.get('ls'): return S[ldr] == 1
        return True
    if rd.get('same'):
        menus = {tuple(frozenset(tiles(p, S)) for p in range(n)) for S in subsets if all(okset(p, S) for p in range(n))}
    else:
        menus = {tuple(frozenset().union(*[tiles(p, S) for S in subsets if okset(p, S)]) for p in range(n))}
    seen = set()
    for menu in menus:
        for pick in product(*menu):
            if pick in seen: continue
            seen.add(pick)
            new = {}; free = [()]
            for j, (f, _, _) in enumerate(rd['upd']):
                u = tuple(t[j] for t in pick)
                if f == 'inp':
                    if mode == 'rand':
                        if rd.get('lucky'):
                            b = Lt(slot(d, n, u.count(0)), slot(d, n, u.count(1)))
                            new[f] = [tuple(b if v is None else v for v in u)]
                        else:
                            new[f] = list(product(*[(0, 1) if v is None else (v,) for v in u]))
                    elif ts: new[f] = [tuple(st['inp'][q] if v is None else (now + 1, v) for q, v in enumerate(u))]
                    else: new[f] = [tuple(st['inp'][q] if v is None else v for q, v in enumerate(u))]
                elif f == 'dec': new[f] = [u]       # raw update: None = nothing decided in this round
                else: new[f] = [u]
            keys = list(new)
            for vals in product(*[new[k] for k in keys]): yield dict(zip(keys, vals))

def canon(inp, ts):
    if not ts: return inp
    times = sorted({t for t, _ in inp}); r = {t: i for i, t in enumerate(times)}
    return tuple((r[t], v) for t, v in inp)

def phase_results(d, n, ph, inp, mode, Lt=None, ties_any=False):
    """All (new inputs, decisions made in this phase as a tuple of None/0/1)."""
    res = set()
    for ldr in range(n):
        confs = {(('inp', inp), ('dec', (None,) * n))}
        for k, rd in enumerate(ph):
            nxt = set()
            for c in confs:
                st = dict(c)
                for new in round_results(d, n, rd, st, ldr, 1000 + k, mode, Lt, ties_any):
                    s2 = dict(st); s2.update(new); nxt.add(tuple(sorted(s2.items())))
            confs = nxt
        for c in confs:
            st = dict(c); res.add((canon(st['inp'], mode == 'ts'), st['dec']))
        if not any(r['cp'] != 'all' for r in ph): break          # no leader used
    return res

def check(d, n, word, loop=None, mode='plain', Lt=None, ties_any=False, verbose=False):
    """word: list of phases run once, in order. loop: optional list of phases repeated for ever afterwards (default: nothing more is decided).
    Returns (two machines can decide differently, some machine can stay undecided for ever)."""
    ts = mode == 'ts'; cache = {}
    def step(key, ph, inp):
        if (key, inp) not in cache: cache[key, inp] = phase_results(d, n, ph, inp, mode, Lt, ties_any)
        return cache[key, inp]
    phases = [('w', i) for i in range(len(word))] + [('l', i) for i in range(len(loop or []))]
    get = {('w', i): p for i, p in enumerate(word)}; get.update({('l', i): p for i, p in enumerate(loop or [])})
    start = [tuple((0, v) for v in c) if ts else c for c in product((0, 1), repeat=n)]
    def nxt(i):
        if i + 1 < len(phases): return i + 1
        return len(word) if loop else None
    # agreement
    todo = [(0, s, frozenset()) for s in start]; seen = set(todo); differ = False
    while todo and not differ:
        i, s, dec = todo.pop()
        for s2, c in step(phases[i], get[phases[i]], s):
            d2 = dec | {v for v in c if v is not None}
            if len(d2) == 2: differ = True; break
            j = nxt(i)
            if j is not None and (j, s2, d2) not in seen: seen.add((j, s2, d2)); todo.append((j, s2, d2))
    # termination of machine 0 (by symmetry any machine)
    layer = set(start); hang = True
    for i in range(len(word)):
        layer = {s2 for s in layer for s2, c in step(phases[i], get[phases[i]], s) if c[0] is None}
        if not layer: hang = False; break
    if hang and loop:
        nodes = {}; todo = [(0, s) for s in layer]; seen = set(todo)
        while todo:
            i, s = todo.pop(); succ = {((i + 1) % len(loop), s2) for s2, c in step(('l', i), loop[i], s) if c[0] is None}
            nodes[i, s] = succ
            for t in succ:
                if t not in seen: seen.add(t); todo.append(t)
        alive = set(nodes)
        while True:
            keep = {a for a in alive if nodes[a] & alive}
            if keep == alive: break
            alive = keep
        hang = any((0, s) in alive for s in layer)
    return differ, hang

def R(send, cp, upd, hear=None, same=False, ls=False, lucky=False):
    return dict(send=send, cp=cp, upd=upd, hear=hear, same=same, ls=ls, lucky=lucky)
