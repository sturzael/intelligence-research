"""Apply the certified comparison to a compiled, bounded language."""
import json
from collections import deque
from math import factorial
from pathlib import Path

from ring_observations import ordered, programs
from vocabulary import BASE, apply

BOUND = 6
SIZES = (7, 8, 9)


def learned_weights():
    raw = Path(__file__).resolve().parents[1]/'D14'/'raw.jsonl'
    fit = json.loads(raw.read_text().splitlines()[0])
    assert fit['alphabet'] == 'LRS'
    # Link this fit to precisely the sign convention used in Cutoff.lean.
    assert fit['chosen'] == [-1, 1, 0]
    return dict(zip(BASE, fit['chosen'], strict=True))


def table(n, weights=None):
    best = {}
    rules = {}
    states = {'': ordered(n)}
    for word in programs(BOUND):
        if word:
            states[word] = apply(states[word[:-1]], word[-1])
        flag = weights is not None and sum(weights[c] for c in word) > 0
        key = (states[word], flag)
        if key in best:
            rules[word] = best[key]
        else:
            best[key] = word
    return rules, len(states)-1


def compile_filter(rules):
    """Track longest suffix that is a proper prefix of a banned word."""
    prefixes = {''}
    for w in rules:
        prefixes.update(w[:i] for i in range(1, len(w)))
    states = ['']
    indices = {'': 0}
    edges = []
    for state in states:
        out = []
        for op in BASE:
            t = state + op
            if any(t[i:] in rules for i in range(len(t))):
                continue
            while t not in prefixes:
                t = t[1:]
            if t not in indices:
                indices[t] = len(states)
                states.append(t)
            out.append((op, indices[t]))
        edges.append(tuple(out))
    return edges


def search(n, edges):
    origin = ordered(n)
    queue = deque([(origin, 0)])
    distances = {origin: 0}
    moves = 0
    while queue:
        x, node = queue.popleft()
        for op, dest in edges[node]:
            moves += 1
            y = apply(x, op)
            if y not in distances:
                distances[y] = distances[x]+1
                queue.append((y, dest))
    return distances, moves


def record(n, method, rules, edges, paths, used, truth, setup, compile_count, fit):
    missing = len(truth)-len(paths)
    wrong = sum(depth != truth[x] for x, depth in paths.items())
    return dict(n=n, method=method, rules=len(rules), states=len(edges),
                compilation=compile_count, dictionary_moves=setup, fit_moves=fit,
                lookups=len(paths), attempted=used, missing=missing, longer=wrong,
                distance_sum=sum(paths.values()))


def run():
    weights = learned_weights()
    fit = sum(2*len(word) for d in range(3, 6) for word in programs(d))
    annotated, cost = table(7, weights)
    reference, reference_cost = table(13)
    assert annotated == reference
    fixed = {'ordinary': ({}, 0), 'cancel': ({'LR': '', 'RL': '', 'SS': ''}, 0),
             'unguarded': table(7), 'bit': (annotated, cost),
             'large': (reference, reference_cost)}
    filters = {method: compile_filter(rules) for method, (rules, _) in fixed.items()}
    for n in SIZES:
        for name, (rules, cost) in [*fixed.items(), ('local', table(n))]:
            build = n == SIZES[0] or name == 'local'
            edges = compile_filter(rules) if name == 'local' else filters[name]
            paths, used = search(n, edges)
            if name == 'ordinary':
                truth = paths
                assert len(truth) == factorial(n)
            yield record(n, name, rules, edges, paths, used, truth, cost if build else 0,
                         len(BASE)*len(edges) if build else 0,
                         fit if name == 'bit' and build else 0)
