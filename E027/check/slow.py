"""A plain, slow check, written from the definitions in lean/Model.lean. It tries every input, every machine and every pattern of lost messages, with no counting tricks.
python3 slow.py                   the two examples of lean/Examples.lean
python3 slow.py random 200 1 2 4  200 random algorithms (seed 1) with d = 2 and up to 4 machines: does every failure show up with d + 1 machines?
A guard is (share needed, predicate), with shares over d. A network promise is (share heard or None, does everybody hear the same?). A round is (promise, guard, ...).
A phase is (stem, fork round or None, line to the inputs, line to the decisions). Without a fork, a line that is empty writes nothing."""
import random, sys, time
from functools import lru_cache
from itertools import product


def gives(d, n, guard, heard):
    """What a machine may write after hearing heard[0] zeros and heard[1] ones."""
    need, pred = guard; a, b = heard
    if need * n >= d * (a + b): return {None}
    if pred == "any": return {v for v in (0, 1) if heard[v]}
    if pred == "min": return {0 if a else 1}
    if pred == "most": return {1 if b > a else 0}
    return {0} if not b else {1} if not a else {None}


@lru_cache(None)
def rounds(d, n, step, x):
    """Every result of one round that sends x and fills one field per guard."""
    (hear, same), *guards = step; menus = set()
    for s in product((0, 1), repeat=n):  # the machines that one machine hears
        if hear is None or hear * n < d * sum(s): menus.add(frozenset(product(*[gives(d, n, g, [sum(s[q] and x[q] == v for q in range(n)) for v in (0, 1)]) for g in guards])))
    if not same: menus = {frozenset().union(*menus)}
    return {tuple(zip(*y)) for m in menus for y in product(m, repeat=n)}


def line(d, n, steps, x):
    xs = {x}
    for step in steps: xs = {y for z in xs for y, in rounds(d, n, step, z)}
    return xs


def phase(d, n, ph, x):
    """Every pair (new inputs, decisions) that a phase can end with from the inputs x."""
    stem, fork, a, b = ph
    new = lru_cache(None)(lambda y: frozenset(tuple(o if u is None else u for o, u in zip(x, i)) for i in line(d, n, a, y)))
    dec = lru_cache(None)(lambda z: frozenset(line(d, n, b, z)))
    ends = {(new(y), dec(z)) for w in line(d, n, stem, x) for y, z in (rounds(d, n, fork, w) if fork else [(w if a else (None,) * n, w if b else (None,) * n)])}
    return {(i, c) for I, C in ends for i in I for c in C}


def check(d, n, alg):
    """The phases repeat for ever. Returns (can two decisions differ?, can some machine wait for ever?)"""
    P = len(alg); every = list(product((0, 1), repeat=n)); nxt = {(k, x): {((k + 1) % P, i, frozenset(c) - {None}, frozenset(p for p in range(n) if c[p] is None)) for i, c in phase(d, n, alg[k], x)} for k in range(P) for x in every}
    todo = [(0, x, frozenset()) for x in every]; seen = set(todo)
    while todo:
        k, x, had = todo.pop()
        for l, i, c, _ in nxt[k, x]:
            if (l, i, had | c) not in seen: seen.add((l, i, had | c)); todo.append((l, i, had | c))
    hang = False
    for p in range(n):
        alive = set(nxt)
        while True:
            keep = {s for s in alive if any(p in waits and (l, i) in alive for l, i, _, waits in nxt[s])}
            if keep == alive: break
            alive = keep
        hang |= any((0, x) in alive for x in every)
    return any(len(had) == 2 for _, _, had in seen), hang


def ordered(g, h): return g[0] <= h[0] and (g[1] == "any" or g[1] == h[1] or h[1] == "all")


def legal(d, alg):
    """The rules of Model.lean. `most` needs an even share, because half of it must fit d too."""
    used = []
    def good(step, on_inputs):
        (hear, _), *guards = step; used.extend(guards)
        return all(k < d and (k or p == "any") and (p not in ("min", "most") or on_inputs) and (p != "most" or k % 2 == 0) and (hear is None or hear < d and k in (0, hear)) for k, p in guards)
    ok = all([good(s, i == 0) for stem, _, _, _ in alg for i, s in enumerate(stem)] + [good(fork, not stem) for stem, fork, _, _ in alg if fork]
             + [good(s, i == 0 and not stem and not fork) for stem, fork, *two in alg for l in two for i, s in enumerate(l)])
    return ok and all(ordered(g, h) or ordered(h, g) for g in used for h in used)


def strict(d): r = (d - 1, False); return (((), None, (), ((r, (d - 1, "all")),)), ((), None, ((r, (d - 1, "min")),), ()))


def cycle(d):
    one, most = (1, False), (d - 1, False)
    return (((), (one, (1, "min"), (1, "all")), (), ((most, (0, "any")),)), ((), ((None, False), (1, "any"), (1, "any")), (((None, True), (0, "any")),), ((most, (0, "any")),)),
            ((), None, (), ((one, (1, "min")), (most, (d - 1, "all")))))


def some_algorithm(d, rng):
    """One to three random phases. All guards come from one random ladder of strictness."""
    every = [(k, p) for k in range(d) for p in ("any", "min", "most", "all") if (k or p == "any") and (p != "most" or k % 2 == 0)]; rng.shuffle(every); ladder = []
    for g in every: ladder += [g] * all(ordered(g, h) or ordered(h, g) for h in ladder)
    def step(on_inputs, guards=1):
        G = [rng.choice([g for g in ladder if on_inputs or g[1] in ("any", "all")]) for _ in range(guards)]; need = {k for k, _ in G if k}
        return ((rng.choice([None, *(range(d) if not need else need if len(need) == 1 else [])]), rng.random() < .3), *G)
    def one():
        stem = (step(True),) if rng.random() < .3 else (); fork = step(not stem, 2) if rng.random() < .6 else None; lines = [tuple(step(i == 0 and not stem and not fork) for i in range(rng.randint(0, 2))) for _ in range(2)]
        return stem, fork, *lines
    return tuple(one() for _ in range(rng.randint(1, 3)))


if __name__ == "__main__":
    if sys.argv[1:2] != ["random"]:
        for name, alg, d, top in (("strict", strict, 2, 5), ("strict", strict, 3, 5), ("cycle", cycle, 2, 5)):
            assert legal(d, alg(d))
            for n in range(1, top + 1): t = time.time(); a, b = check(d, n, alg(d)); print(f"{name}, d = {d}, {n} machines: {'can disagree' if a else 'never disagrees'}, {'can wait for ever' if b else 'always decides'}  ({time.time() - t:.1f} s)", flush=True)
    else:
        many, seed, d, top = map(int, sys.argv[2:]); rng = random.Random(seed); tally = {}; bad = 0
        for _ in range(many):
            alg = some_algorithm(d, rng); assert legal(d, alg); R = [check(d, n, alg) for n in range(1, top + 1)]; small = R[d]; rounds.cache_clear()
            wrong = any(a and not small[0] or b and not any(small) for a, b in R); bad += wrong
            if wrong: print("AGAINST THE THEOREM:", alg, R)
            key = tuple("fails" if any(r) else "works" for r in R); tally[key] = tally.get(key, 0) + 1
        print(f"d = {d}, {many} random algorithms, 1 to {top} machines: {bad} go against the theorem\n" + "\n".join(f"  {' '.join(k)}  {c}" for k, c in sorted(tally.items())))
