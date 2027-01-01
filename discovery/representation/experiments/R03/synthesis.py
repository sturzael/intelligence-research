"""Exact two-bit readout synthesis from an abstract finite set of constraints."""
from itertools import combinations, combinations_with_replacement
import operator

OPS = {"<": operator.lt, ">": operator.gt, "=": operator.eq, "!=": operator.ne,
       "<=": operator.le, ">=": operator.ge}


def atoms(features):
    for x, other in (("a", "b"), ("b", "a")):
        if x not in features:
            continue
        for y in ("0", "g", "-g", other, "-" + other, "1", "-1"):
            if y.lstrip("-") not in features and y not in ("0", "1", "-1"):
                continue
            for op in OPS:
                yield op, x, y


def evaluate(tree, env):
    op, x, y = tree
    if op == "and":
        return evaluate(x, env) and evaluate(y, env)
    if op == "or":
        return evaluate(x, env) or evaluate(y, env)
    z = y.lstrip("-")
    rhs = int(z) if z.isdigit() else env[z]
    return OPS[op](env[x], -rhs if y.startswith("-") else rhs)


def read(rules, row):
    env = dict(zip("abg", row, strict=True))
    return tuple(evaluate(rule, env) for rule in rules)


def synthesize(features, rows, equal, unequal):
    """No labels for individual words. A bit must be constant on every positive pair."""
    attempts = [0, 0, 0]
    levels = [[], [], []]
    seen = set()

    def keep(level, tree, vector):
        attempts[level] += 1
        if vector not in seen:
            seen.add(vector)
            levels[level].append((tree, vector))

    envs = [dict(zip(features, row, strict=True)) for row in rows]
    for expr in atoms(features):
        keep(0, expr, sum(1 << i for i, e in enumerate(envs) if evaluate(expr, e)))
    for j in (1, 2):
        pairs = (combinations_with_replacement(levels[0], 2) if j == 1 else
                 ((a, b) for a in levels[0] for b in levels[1]))
        for (left, x), (right, y) in pairs:
            keep(j, ("and", left, right), x & y)
            keep(j, ("or", left, right), x | y)

    def split(vec, i, j):
        return ((vec >> i) ^ (vec >> j)) & 1

    full = (1 << len(rows))-1
    excluded = {0, full}
    bits = []
    for size, group in enumerate(levels, 1):
        for tree, vector in group:
            if vector in excluded:
                continue
            excluded.update((vector, full ^ vector))
            if any(split(vector, *p) for p in equal):
                continue
            mask = sum(1 << k for k, p in enumerate(unequal) if split(vector, *p))
            bits.append((size, tree, mask))

    target = (1 << len(unequal))-1
    attempts_by_cost = {}
    fits = []
    for cost in (2, 3, 4):
        tested = 0
        for (u, x, left), (v, y, right) in combinations(bits, 2):
            if u+v != cost:
                continue
            tested += 1
            if left | right == target:
                fits.append([x, y])
        attempts_by_cost[cost] = tested
        if fits:
            break
    return dict(attempts=attempts, vectors=[len(level) for level in levels],
                admissible_bits=len(bits), pairs_tested=attempts_by_cost,
                winners=fits, minimum_cost=cost if fits else None)
