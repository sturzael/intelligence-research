"""Small reversible program language. No external packages."""
from collections import Counter
from itertools import combinations
from math import factorial

BASE = ('L', 'R', 'S')
PAIRS = ('LL', 'LS', 'RR', 'RS', 'SL', 'SR')
LIBRARIES = list(combinations(PAIRS, 2))


def apply(state, program):
    for op in program:
        if op == 'L':
            state = state[1:] + state[:1]
        elif op == 'R':
            state = state[-1:] + state[:-1]
        elif op == 'S':
            state = state[1] + state[0] + state[2:]
        else:
            raise ValueError(op)
    return state


def inverse(word):
    return word[::-1].translate(str.maketrans('LRS', 'RLS'))


def start(n):
    return 'ABCDEFG'[:n]


def sweep(n, words):
    """Per target: first path, uncompiled effort, compiled effort."""
    origin = start(n)
    queue = [origin]
    seen = {origin: ((), 0, 0)}
    effort = compiled = 0
    for state in queue:
        for word in BASE + words:
            effort += len(word)
            compiled += 1
            dest = apply(state, word)
            if dest not in seen:
                seen[dest] = (seen[state][0] + (word,), effort, compiled)
                queue.append(dest)
                if len(seen) == factorial(n):
                    return seen
    raise AssertionError('incomplete search')


def train():
    primitive = sweep(5, ())
    counts = Counter()
    for path, _, _ in primitive.values():
        counts.update(a+b for a, b in zip(path, path[1:]))
    frequent = tuple(sorted(sorted(PAIRS, key=lambda p: (-counts[p], p))[:2]))
    totals = {w: sum(t[1] for t in sweep(5, w).values()) for w in LIBRARIES}
    return {'base': (), 'frequent': frequent, 'cost': min(totals, key=totals.get)}


def solve(target, words, both, budget):
    origin = start(len(target))
    fronts = [[origin], [target]]
    paths = [{origin: ''}, {target: ''}]
    used = 0
    if target == origin:
        return '', 0
    while fronts[0] and fronts[1]:
        side = int(both and len(fronts[1]) < len(fronts[0]))
        layer = []
        for state in fronts[side]:
            for word in BASE + words:
                if used + len(word) > budget:
                    return None, used
                used += len(word)
                dest = apply(state, inverse(word) if side else word)
                if dest in paths[side]:
                    continue
                prior = paths[side][state]
                paths[side][dest] = word + prior if side else prior + word
                if dest in paths[1-side]:
                    return paths[0][dest] + paths[1][dest], used
                layer.append(dest)
        fronts[side] = layer
    return None, used
