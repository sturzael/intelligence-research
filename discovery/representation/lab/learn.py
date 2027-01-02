"""R01 and R02 fitting. Accept only a nested partition of token strings."""
from itertools import combinations, product

ALPHABET = "LRX"


def examples(data):
    for cell in data:
        labelled = [(w, k) for k, group in enumerate(cell) for w in group]
        for (a, i), (b, j) in combinations(labelled, 2):
            yield a, b, i == j


def counts(word):
    return tuple(word.count(t) for t in ALPHABET)


def signed(word):
    return word.count("L") - word.count("R")


CONTROLS = {"order": lambda w: 0, "sign": lambda w: signed(w) < 0,
            "drift": signed, "counts": counts, "identity": lambda w: w}


def assess(pairs, tag):
    errors = {"merges": 0, "splits": 0}
    for a, b, same in pairs:
        if (tag(a) == tag(b)) != same:
            errors["splits" if same else "merges"] += 1
    return errors


def counter_search(pairs):
    def choice(weights):
        table = dict(zip(ALPHABET, weights, strict=True))
        errors = assess(pairs, lambda w: sum(table[t] for t in w))
        return sum(errors.values()), sum(map(abs, weights)), weights, errors

    attempts = [choice(v) for v in product(range(-2, 3), repeat=3)]
    loss, _, weights, errors = min(attempts)
    return dict(tried=len(attempts), weights=weights, errors=errors,
                perfect=sum(row[0] == 0 for row in attempts), loss=loss)


def inverse_letters(pairs):
    units = {a + b for a, b, same in pairs
             if same and "" in (a, b) and len(a + b) == 2}
    paired = sorted(t for t in ALPHABET if t + t not in units)
    solo, = sorted(set(ALPHABET) - set(paired))
    a, b = paired
    if units != {a + b, b + a, solo + solo}:
        raise ValueError("unexpected cancellation structure")
    return a, b, solo


def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def generators(q):
    # Relabel the cycle through 0 first, then other cycles by length.
    for first in range(1, q + 1):
        for rest in partitions(q - first):
            perm = []
            for width in (first,) + rest:
                start = len(perm)
                perm.extend(range(start + 1, start + width))
                perm.append(start)
            yield tuple(perm)


def involutions(q):
    image = [-1] * q

    def fill():
        if -1 not in image:
            yield tuple(image)
            return
        i = image.index(-1)
        for j in range(i, q):
            if image[j] < 0:
                image[i], image[j] = j, i
                yield from fill()
                image[i] = image[j] = -1

    yield from fill()


def machine_tag(machine, word):
    state = 0
    for t in word:
        state = machine[t][state]
    return state


def machines(pairs, lower):
    a, b, c = inverse_letters(pairs)
    history = []
    # Trying negative pairs first only shortens the rejection path.
    constraints = sorted(pairs, key=lambda p: p[2])
    for q in range(lower, 10):
        tried = fits = 0
        best = None
        choices = list(involutions(q))
        for perm in generators(q):
            inv = tuple(perm.index(i) for i in range(q))
            for rev in choices:
                machine = {a: perm, b: inv, c: rev}
                tried += 1
                if all((machine_tag(machine, x) == machine_tag(machine, y)) == s
                       for x, y, s in constraints):
                    fits += 1
                    table = tuple(machine[t] for t in ALPHABET)
                    if best is None or table < best:
                        best = table
        history.append(dict(states=q, tried=tried, fits=fits))
        if best is not None:
            return history, dict(zip(ALPHABET, best, strict=True))
    return history, None


def learn(data):
    pairs = list(examples(data))
    # Label rank within each group gives a lookup-table upper bound.
    lookup = {w: i for cell in data for i, group in enumerate(cell) for w in group}
    largest = max(data, key=len)
    lower = len(largest)
    result = dict(words=len(lookup), pairs=len(pairs),
                  different=sum(not p[2] for p in pairs),
                  needed=lower, witnesses=[g[0] for g in largest],
                  lookup=assess(pairs, lookup.__getitem__),
                  controls={k: assess(pairs, v) for k, v in CONTROLS.items()})
    result["counter"] = counter_search(pairs)
    if result["counter"]["loss"] == 0:
        result["selected"] = "counter"
        return result
    result["obstruction"] = next(([a, b] for a, b, same in pairs
                                  if not same and counts(a) == counts(b)), None)
    result["history"], machine = machines(pairs, lower)
    result["machine"] = machine
    result["selected"] = "machine" if machine else "none"
    if machine:
        result["machine_errors"] = assess(pairs, lambda w: machine_tag(machine, w))
    return result


def bit(rule, word):
    x = 0
    for letter in word:
        a, b = rule[ALPHABET.index(letter)]
        x = a * x + b
    return x < 0


def affine_tag(rules, word):
    return tuple(bit(rule, word) for rule in rules)


def cost(rule):
    return sum((a != 1) + (b != 0) for a, b in rule)


def affine(data):
    pairs = list(examples(data))
    words = [w for cell in data for group in cell for w in group]
    negative = [(a, b) for a, b, s in pairs if not s]
    full = (1 << len(negative)) - 1
    reps = {}
    tested = clean = 0
    for rule in product(list(product((-1, 0, 1), repeat=2)), repeat=3):
        tested += 1
        tags = {w: bit(rule, w) for w in words}
        if any(tags[a] != tags[b] for a, b, s in pairs if s):
            continue
        clean += 1
        mask = sum(1 << i for i, (a, b) in enumerate(negative) if tags[a] != tags[b])
        if mask and (mask not in reps or (cost(rule), rule) < (cost(reps[mask]), reps[mask])):
            reps[mask] = rule
    result = dict(tested=tested, no_splits=clean, distinct_masks=len(reps),
                  search=[], winner=None)
    for width in range(1, 4):
        tries = covers = 0
        best = None
        for masks in combinations(reps, width):
            tries += 1
            union = 0
            for mask in masks:
                union |= mask
            if union != full:
                continue
            covers += 1
            rules = tuple(sorted(reps[m] for m in masks))
            key = sum(map(cost, rules)), rules
            if best is None or key < best:
                best = key
        result["search"].append(dict(width=width, tried=tries, covers=covers))
        if best is not None:
            result["cost"], result["winner"] = best
            result["errors"] = assess(pairs, lambda w: affine_tag(best[1], w))
            break
    return result
