"""Anonymous update search. No puzzle interpreter, past fits or test cases here."""
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from synthesis import synthesize


def clique(edges, k):
    """A complete subgraph certifies that at least k different tags are needed."""
    adj = {}
    for x, y in edges:
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)

    def visit(options, needed):
        if not needed:
            return []
        if len(options) < needed:
            return None
        for i, x in enumerate(options):
            rest = visit([y for y in options[i+1:] if y in adj[x]], needed-1)
            if rest is not None:
                return [x, *rest]
        return None
    return visit(sorted(x for x in adj if len(adj[x]) >= k-1), k)


def step(rule, w, x=0):
    for letter in w:
        a, b = rule[int(letter)]
        x = a*x + b
    return x


def bank(identities, additive):
    """Sign representatives. The zero register is represented by the identity."""
    coeffs = list(product((1,) if additive else (-1, 0, 1), (-1, 0, 1)))
    result = []
    for rule in product(coeffs, repeat=3):
        first = next((b for _, b in rule if b), 0)
        if first != 1 and rule != ((1, 0),)*3:
            continue
        violations = sum(any(step(rule, w, x) != x for x in (0, 1))
                         for w in identities)
        changes = sum((a != 1) + (b != 0) for a, b in rule)
        result.append((violations, changes, rule))
    return sorted(result)


def spanning_forest(n, edges):
    """Keep the same equality closure with fewer constraints."""
    parents = list(range(n))
    def root(x):
        while x != parents[x]:
            parents[x] = parents[parents[x]]
            x = parents[x]
        return x
    forest = []
    for x, y in edges:
        a, b = root(x), root(y)
        if a != b:
            forest.append((x, y))
            parents[a] = b
    return forest


def closure(u, v, base, positives, negatives):
    # A shared reading at a fixed gap is one node, even across output groups.
    idx = {}
    nodes = []
    for g, w in base:
        row = u[w], v[w], g
        nodes.append(idx.setdefault(row, len(idx)))
    parent = list(range(len(idx)))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y in positives:
        p, q = root(nodes[x]), root(nodes[y])
        if p != q:
            parent[p] = q
    edges = set()
    for x, y in negatives:
        p, q = root(nodes[x]), root(nodes[y])
        if p == q:
            return "closure_conflicts"
        edges.add((min(p, q), max(p, q)))
    if clique(edges, 5) is not None:
        return "clique_conflicts"
    return None


def formulas(u, v, base, positives, negatives):
    inputs = [(u[w], v[w], g) for g, w in base]
    rows = sorted(set(inputs))
    idx = {r: i for i, r in enumerate(rows)}
    nodes = [idx[r] for r in inputs]

    def compress(edges):
        return sorted({(min(nodes[x], nodes[y]), max(nodes[x], nodes[y])) for x, y in edges})

    return synthesize("abg", rows, compress(positives), compress(negatives))


def run(request):
    if request["mode"] == "exception":
        return {"witness": clique(request["edges"], 6)}
    mode = request["mode"]
    data = request["observations"]
    identities = set()
    keys = []
    positives, negatives = [], []
    for gap, strings, pairs in data:
        idx = {s: len(keys)+i for i, s in enumerate(strings)}
        keys.extend((gap, s) for s in strings)
        for x, y, same in pairs:
            (positives if same else negatives).append((idx[x], idx[y]))
            if same and x == "" and len(y) == 2:
                identities.add(y)
    words = sorted({s for _, s in keys}, key=lambda w: (len(w), w))
    ids = {w: i for i, w in enumerate(words)}
    instructions = [(ids[w[:-1]], int(w[-1])) for w in words[1:]]
    base = [(g, ids[w]) for g, w in keys]
    forest = spanning_forest(len(base), positives)
    if mode == "fixed":
        rules = [(0, 0, rule) for rule in request["given"]]
        candidates = [(0, 1)]
    else:
        rules = bank(sorted(identities), mode == "additive")
        def rank(pair):
            i, j = pair
            return (rules[i][0]+rules[j][0], rules[i][1]+rules[j][1], i, j)
        candidates = sorted(combinations_with_replacement(range(len(rules)), 2), key=rank)
        if mode == "random":
            Random(request["seed"]).shuffle(candidates)

    states, masks = [], []
    for _, _, rule in rules:
        values = [0]
        for parent, op in instructions:
            m, c = rule[op]
            values.append(m*values[parent] + c)
        masks.append(sum(1 << i for i, (x, y) in enumerate(negatives)
                         if values[base[x][1]] == values[base[y][1]]))
        states.append(values)
    result = dict(mode=mode, identities=sorted(identities), registers=len(rules),
                  prefix_updates=len(instructions)*len(rules),
                  mask_tests=len(negatives)*len(rules),
                  total_pairs=len(candidates), visited=0, immediate_conflicts=0,
                  closure_conflicts=0, clique_conflicts=0, survivors=0,
                  searches=[], winner=None)
    for i, j in candidates:
        result["visited"] += 1
        if masks[i] & masks[j]:
            result["immediate_conflicts"] += 1
            continue
        u, v = states[i], states[j]
        reject = closure(u, v, base, forest, negatives)
        if reject:
            result[reject] += 1
            continue
        result["survivors"] += 1
        if mode == "diagnostic":
            continue
        out = formulas(u, v, base, positives, negatives)
        winners = out.pop("winners")
        result["searches"].append(dict(position=result["visited"], updates=[rules[i][2], rules[j][2]],
                                       ties=len(winners), **out))
        if winners:
            result["winner"] = dict(updates=[rules[i][2], rules[j][2]], bits=winners[0])
            break
        if len(result["searches"]) == 8:
            break
    return result


if __name__ == "__main__":
    import resource
    from time import perf_counter_ns
    obj = json.load(sys.stdin)
    start = perf_counter_ns()
    answer = run(obj)
    timing = dict(wall_ns=perf_counter_ns()-start,
                  peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print(json.dumps([answer, timing], sort_keys=True))
