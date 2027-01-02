"""Brute-force checker for core ConsL algorithms with yes/no inputs.

Written from the CAV 2017 paper (sections 2, 3, 5) and the thesis (4.4.1, 6.1) only,
before opening any Lean or Python file of the project.

Notation of the paper:
  guard  = (th, pred)            th a Fraction in [0,1), pred in any, smor, min, all=
  round  = (send_field, ((guard, upd_field), ...))
  phase  = (round, ...)
  label  = frozenset of 'uf' and ('th', c)
  word   = (prefix, cycle), each a tuple of (phase_name, (label, label, ...)), one label per round
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product

BOT = None
KEEPS = ('inp', 'dec')          # fields whose fallback is their old value
BELOW = {('any', p) for p in ('any', 'smor', 'min', 'all=')} | \
        {(p, p) for p in ('any', 'smor', 'min', 'all=')} | \
        {(p, 'all=') for p in ('any', 'smor', 'min', 'all=')}


# ---------------------------------------------------------------- syntax: R1 to R4

def guards_of(phases):
    return {g for ph in phases for (_, ins) in ph for (g, _) in ins}


def lu(phase, f, i):
    """Latest update of f before round i (rounds count from 1), or 0."""
    return max([j for j in range(1, i) if any(u == f for _, u in phase[j - 1][1])], default=0)


def phase_graph(phase):
    nodes, edges = set(), set()
    for i, (send, ins) in enumerate(phase, 1):
        src = (lu(phase, send, i), send)
        if src[0] == 0:
            nodes.add(src)
        for _, u in ins:
            nodes.add((i, u))
            edges.add((src, (i, u)))
    return nodes, edges


def r1(phase, only_leaves=True):
    """(R1). only_leaves=True is the CAV version, False the thesis version (dead ends allowed)."""
    nodes, edges = phase_graph(phase)
    root = (0, 'inp')
    if root not in nodes:
        return False
    for v in nodes:                                     # a tree rooted at (0, inp)
        if sum(1 for (_, b) in edges if b == v) != (0 if v == root else 1):
            return False
    leaves = {v for v in nodes if all(a != v for (a, _) in edges)}
    for f in KEEPS:
        late = [v for v in nodes if v[1] == f and v[0] > 0]
        if len(late) > 1 or any(v not in leaves for v in late):
            return False
    if only_leaves and any(v[1] not in KEEPS or v[0] == 0 for v in leaves):
        return False
    return True


def below(g, h):
    return g[0] <= h[0] and (g[1], h[1]) in BELOW


def r2(phases):
    gs = list(guards_of(phases))
    return all(below(g, h) or below(h, g) for g in gs for h in gs)


def r3(phases):
    return all(g[1] not in ('min', 'smor') or send == 'inp'
               for ph in phases for (send, ins) in ph for (g, _) in ins)


def r4(phases):
    return all(g[0] != 0 or g[1] == 'any' for g in guards_of(phases))


def once_per_list(phases):
    return all(len({u for _, u in ins}) == len(ins) for ph in phases for (_, ins) in ph)


def legal(phases, only_leaves=True):
    return (once_per_list(phases) and all(r1(p, only_leaves) for p in phases)
            and r2(phases) and r3(phases) and r4(phases))


def denominator(phases):
    """d of Theorem 2: least common denominator of T_A (1 for an empty set)."""
    from math import lcm
    out = 1
    for th, pred in guards_of(phases):
        out = lcm(out, (th / 2 if pred == 'smor' else th).denominator)
    return out


# ---------------------------------------------------------------- semantics

def sat(M, guard, v, n):
    """M |= G(v), section 3.3. M lists the received messages, blanks included."""
    th, pred = guard
    R = [m for m in M if m is not BOT]
    if not len(R) > th * n:
        return False
    if pred == 'any':
        return R.count(v) > 0
    if pred == 'all=':
        return R.count(v) == len(R)
    if pred == 'min':
        return v == min(R)
    if pred == 'smor':
        return all(R.count(v) >= R.count(w) and (R.count(v) != R.count(w) or v <= w)
                   for w in (0, 1))
    raise ValueError(pred)


@lru_cache(maxsize=None)
def winners(M, guard, n):
    return tuple(v for v in (0, 1) if sat(M, guard, v, n))


def realizable(phases, rnd, label):
    """(L3): the promised share must be a threshold of some guard of the algorithm,
    and every guard of the round has threshold 0 or that share."""
    ths = {g[0] for g in guards_of(phases)}
    for l in label:
        if l != 'uf':
            if l[1] not in ths or any(g[0] not in (0, l[1]) for g, _ in rnd[1]):
                return False
    return True


@lru_cache(maxsize=None)
def received(sent, label):
    """All multisets that one heard-of set allowed by the label can deliver."""
    n = len(sent)
    shares = [l[1] for l in label if l != 'uf']
    out = set()
    for k in range(n + 1):
        if all(k > c * n for c in shares):
            for ho in combinations(range(n), k):
                out.add(tuple(sorted((sent[q] for q in ho), key=lambda m: (m is BOT, m or 0))))
    return tuple(out)


class Alg:
    def __init__(self, phases, word):
        """phases: dict name -> phase; word: (prefix, cycle) as described above."""
        self.phases = phases
        self.word = word
        names = {'inp', 'dec'}
        for ph in phases.values():
            for send, ins in ph:
                names.add(send)
                names.update(u for _, u in ins)
        self.fields = ('inp', 'dec') + tuple(sorted(names - {'inp', 'dec'}))
        self.at = {f: i for i, f in enumerate(self.fields)}
        plist = list(phases.values())

        def rounds(part):
            return [(r, l) for name, labels in part for r, l in zip(phases[name], labels, strict=True)]
        self.prefix, self.cycle = rounds(word[0]), rounds(word[1])
        self.empty = not all(realizable(plist, r, l) for r, l in self.prefix + self.cycle)

    def local_next(self, old, M, rnd, n):
        """All new local states of a process with old state `old` that received M."""
        choices = []
        for guard, f in rnd[1]:
            vals = winners(M, guard, n)
            if not vals:
                vals = (old[self.at[f]] if f in KEEPS else BOT,)
            choices.append([(self.at[f], v) for v in vals])
        out = set()
        for pick in product(*choices):
            new = list(old)
            for i, v in pick:
                new[i] = v
            out.add(tuple(new))
        return out

    def step(self, state, rnd, label, first_undecided):
        """All next global states. Process 0 is kept apart if first_undecided, and must stay undecided."""
        n = len(state)
        sent = [p[self.at[rnd[0]]] for p in state]
        sent = tuple(sorted(sent, key=lambda m: (m is BOT, m or 0)))
        Ms = received(sent, label)
        groups = [[M] for M in Ms] if 'uf' in label else [Ms]
        out = set()
        for group in groups:                 # one shared heard-of set, or a free choice each
            if not group:
                continue
            memo = {}

            def options(old):
                if old not in memo:
                    memo[old] = set().union(*(self.local_next(old, M, rnd, n) for M in group))
                return memo[old]
            if first_undecided:
                heads = [s for s in options(state[0]) if s[1] is BOT]
                rest = state[1:]
            else:
                heads, rest = [None], state
            partial = {()}
            for old in rest:
                partial = {insert(part, s) for part in partial for s in options(old)}
            for h in heads:
                for part in partial:
                    out.add(part if h is None else (h,) + part)
        return out

    def starts(self, n):
        for k in range(n + 1):
            yield [0] * (n - k) + [1] * k

    def local0(self, v):
        return (v,) + (BOT,) * (len(self.fields) - 1)

    def agreement(self, n):
        """True iff no run has two decisions on different values, at any two times."""
        if self.empty:
            return True
        cur = {(frozenset(), tuple(sorted((self.local0(v) for v in inputs), key=key)))
               for inputs in self.starts(n)}

        def walk(cur, rounds):
            for rnd, label in rounds:
                nxt = set()
                for seen, st in cur:
                    for s in self.step(st, rnd, label, False):
                        d = seen | {p[1] for p in s if p[1] is not BOT}
                        if len(d) > 1:
                            return None
                        nxt.add((d, s))
                cur = nxt
            return cur
        cur = walk(cur, self.prefix)
        if cur is None:
            return False
        reach = set(cur)
        while True:
            cur = walk(cur, self.cycle)
            if cur is None:
                return False
            cur -= reach
            if not cur:
                return True
            reach |= cur

    def termination(self, n):
        """True iff in every infinite run every process decides at some time."""
        if self.empty:
            return True
        cur = set()
        for inputs in self.starts(n):
            for v in set(inputs):
                rest = list(inputs)
                rest.remove(v)
                cur.add((self.local0(v),) + tuple(sorted((self.local0(w) for w in rest), key=key)))

        def walk(cur, rounds):
            for rnd, label in rounds:
                nxt = set()
                for st in cur:
                    nxt |= self.step(st, rnd, label, True)
                cur = nxt
            return cur
        cur = walk(cur, self.prefix)
        seen = set()
        while cur:                       # empty after k turns: no infinite run; repeats: there is one
            fr = frozenset(cur)
            if fr in seen:
                return False
            seen.add(fr)
            cur = walk(cur, self.cycle)
        return True

    def solves(self, n):
        return self.agreement(n) and self.termination(n)


def key(local):
    return tuple(-1 if v is BOT else v for v in local)


def insert(part, s):
    """Insert a local state into a sorted tuple (processes are interchangeable)."""
    k = key(s)
    i = 0
    while i < len(part) and key(part[i]) < k:
        i += 1
    return part[:i] + (s,) + part[i:]


# ---------------------------------------------------------------- small helpers for writing algorithms

def th(c):
    return ('th', F(c))


def lab(*ls):
    return frozenset(ls)


if __name__ == '__main__':
    # one-third rule, figure 2, with one good word of its predicate
    G = F(2, 3)
    otr = ((('inp'), (((G, 'all='), 'dec'), ((G, 'smor'), 'inp'))),)
    assert legal([otr]) and denominator([otr]) == 3
    good = lab('uf', th(G))
    for word, name in [(((('P', (good,)), ('P', (lab(th(G)),))), (('P', (lab(),)),)), 'good word'),
                       (((), (('P', (lab(),)),)), 'no promises')]:
        a = Alg({'P': otr}, word)
        print('one-third rule,', name, [(n, a.agreement(n), a.termination(n)) for n in range(1, 6)])
    # figure 5
    H = F(1, 2)
    p1 = (('inp', (((H, 'min'), 'inp'), ((H, 'all='), 'vote'))), ('vote', (((F(0), 'any'), 'dec'),)))
    p2 = (('inp', (((H, 'min'), 'inp'),)),)
    p3 = (('inp', (((H, 'all='), 'dec'),)),)
    assert legal([p1, p2, p3]) and denominator([p1, p2, p3]) == 2
    m = lab(th(H))
    a = Alg({'1': p1, '2': p2, '3': p3}, ((('1', (m, m)), ('2', (m,))), (('3', (m,)),)))
    print('figure 5', [(n, a.agreement(n), a.termination(n)) for n in range(1, 6)])
