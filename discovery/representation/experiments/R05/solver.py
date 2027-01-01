"""R05. The learner sees equivalence classes of strings, never a ring."""
from collections import defaultdict, deque
from itertools import combinations, product


def short(w):
    return len(w), w


def key(xy):
    x, y = xy
    return max(len(x), len(y)), len(x)+len(y), short(x), short(y)


def readings(w):
    a = b = 0
    for op in w:
        if op == "2":
            b = -b
        else:
            step = 1 if op == "0" else -1
            a, b = a+step, b+step
    return a, b


def old(g, ab):
    a, b = ab
    return a < 0, a == b or (a < g and b < g)


def improve(best, x, y):
    pair = tuple(sorted((x, y), key=short))
    return pair if best is None or key(pair) < key(best) else best


def clashes(g, cells):
    """A vertex is an observed (a,b) at this gap. Paths witness forced identity."""
    graph = defaultdict(dict)
    negatives = []
    merge = split = None
    direct = None
    biggest = []
    for cell in cells:
        if len(cell) > len(biggest):
            biggest = [group[0] for group in cell]
        earlier = {}
        seen = {}
        for group in cell:
            values = {}
            tags = {}
            for word in group:  # already shortlex
                ab = readings(word)
                values.setdefault(ab, word)
                tags.setdefault(old(g, ab), word)
            for x, y in combinations(tags.values(), 2):
                split = improve(split, x, y)
            for tag, word in tags.items():
                if tag in earlier:
                    merge = improve(merge, earlier[tag], word)
                earlier.setdefault(tag, word)
            for v, word in values.items():
                if v in seen:
                    direct = improve(direct, seen[v], word)
                seen.setdefault(v, word)
            root = readings(group[0])
            for v, word in values.items():
                if v != root:
                    graph[root].setdefault(v, (group[0], word))
                    graph[v].setdefault(root, (word, group[0]))
        negatives.extend(combinations((group[0] for group in cell), 2))
    conflict = None
    if direct:
        conflict = dict(separate=direct, join=[])
    else:
        for x, y in negatives:
            src, end = readings(x), readings(y)
            queue = deque([src])
            parent = {src: None}
            while queue and end not in parent:
                u = queue.popleft()
                for v in graph[u]:
                    if v not in parent:
                        parent[v] = u
                        queue.append(v)
            if end in parent:
                path = []
                while end != src:
                    u = parent[end]
                    path.append(graph[u][end])
                    end = u
                conflict = dict(separate=(x, y), join=path[::-1])
                break
    return dict(g=g, merge=merge, split=split, conflict=conflict, clique=biggest)


# A description is a JSON list. Index 0 means an inherited question.
# 1 compares the two counters. 2 reduces a predicate on prefixes modulo two.
OLD = [[0, 0], [0, 1]]


def menu(prefix):
    weights, constants = (0, 1, -1), (0, 1, -1, 2, -2)
    if not prefix:
        yield from OLD
        for args in product(range(4), weights, constants, (">=", "=")):
            yield [1, *args]
    else:
        for args in product("012", (1, 2, -1, -2), weights, weights, constants):
            yield [2, *args]


def evaluate(rule, g, ab, w):
    a, b = ab
    if rule[0] == 0:
        return old(g, ab)[rule[1]]
    if rule[0] == 1:
        _, col, k, c, relation = rule
        x = (a, b, a+b, a-b)[col]
        y = k*g+c
        return x >= y if relation == ">=" else x == y
    _, kind, u, v, k, c = rule
    threshold = k*g+c-v*a
    i, parity = 0, False
    for op in w:
        if op == kind and u*i >= threshold:
            parity = not parity
        if op != "2":
            i += 1 if op == "0" else -1
    return parity


def run_tag(program, g, w):
    ab = readings(w)
    return tuple(evaluate(rule, g, ab, w) for rule in program)


def compress(data):
    """One equality star per label. Only compare class representatives across labels."""
    examples, positive, negative = [], [], []
    for g, cells in data:
        for cell in cells:
            heads = []
            for group in cell:
                start = len(examples)
                heads.append(start)
                for w in group:
                    examples.append((g, readings(w), w))
                positive.extend((start, j) for j in range(start+1, len(examples)))
            negative.extend(combinations(heads, 2))
    return examples, positive, negative


def add_bits(pool, work, sample, prefix):
    examples, positive, negative = sample
    for rule in menu(prefix):
        work["candidates"] += 1
        vec = [evaluate(rule, *row) for row in examples]
        work["evaluations"] += len(vec)
        if prefix:
            work["prefix_steps"] += work["letters"]
        if any(vec[x] != vec[y] for x, y in positive):
            work["rejected_positive"] += 1
            continue
        mask = sum(1 << k for k, (x, y) in enumerate(negative) if vec[x] != vec[y])
        if mask:
            pool.setdefault(mask, rule)
        else:
            work["no_separations"] += 1


def cover(pool, m, width, work):
    """Exact bounded set cover. Duplicates in training are dependent."""
    choices = [[v for v in pool if v & (1 << k)] for k in range(m)]
    order = sorted(range(m), key=lambda j: len(choices[j]))
    failed = set()
    initial = work["visits"]

    def dfs(remain, limit):
        if work["visits"] >= 2_000_000:
            raise OverflowError
        work["visits"] += 1
        if not remain:
            return []
        if not limit or (remain, limit) in failed:
            return None
        k = next(j for j in order if remain & (1 << j))
        for mask in sorted(choices[k], key=lambda x: -(x & remain).bit_count()):
            tail = dfs(remain & ~mask, limit-1)
            if tail is not None:
                return [pool[mask], *tail]
        failed.add((remain, limit))
        return None
    log = dict(bits=width, pool=len(pool))
    work["attempts"].append(log)
    try:
        return dfs((1 << m)-1, width)
    finally:
        log["visits"] = work["visits"]-initial


def choose(data, diagnosis=None):
    """With no diagnosis, restart on the complete menu at one bit."""
    if diagnosis and all(not (d["merge"] or d["split"]) for d in diagnosis):
        return dict(decision="keep", program=OLD)
    sample = compress(data)
    work = dict(words=len(sample[0]), letters=sum(len(r[2]) for r in sample[0]),
                equal=len(sample[1]), different=len(sample[2]), candidates=0,
                evaluations=0, prefix_steps=0, rejected_positive=0, no_separations=0,
                visits=0, attempts=[])
    first = max((len(d["clique"])-1).bit_length() for d in diagnosis) if diagnosis else 1
    refit = bool(diagnosis) and not any(d["conflict"] for d in diagnosis)
    work.update(lower_start=first, try_counter_only=refit)
    basic = {}
    add_bits(basic, work, sample, False)
    whole = None
    try:
        for bits in range(first, 7):
            for prefix in ([False, True] if refit else [True]):
                if prefix and whole is None:
                    whole = dict(basic)
                    add_bits(whole, work, sample, True)
                program = cover(whole if prefix else basic, len(sample[2]), bits, work)
                if program is not None:
                    action = "prefix" if any(r[0] == 2 for r in program) else "readout"
                    return dict(decision=action, program=program, work=work)
    except OverflowError:
        return dict(decision="visit limit", program=None, work=work)
    return dict(decision="no cover", program=None, work=work)
