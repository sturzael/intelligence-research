"""Compare full partitions without iterating over all pairs."""
from ring_observations import observe, ordered, programs


def cursor(n, word):
    cells = list(ordered(n))
    head = 0
    for op in word:
        if op == 'S':
            a, b = head % n, (head + 1) % n
            cells[a], cells[b] = cells[b], cells[a]
        else:
            head += 1 if op == 'L' else -1
    return ''.join(cells[(head + j) % n] for j in range(n)), head


def observations(n, words):
    for word in words:
        output = observe(n, word)
        alternative, count = cursor(n, word)
        assert output == alternative
        assert count == word.count('L') - word.count('R')
        yield output, count


def score(words, keys, reference):
    sizes, intersections, first = {}, {}, {}
    equal = broken = 0
    witness = None
    for word, key, ref in zip(words, keys, reference, strict=True):
        before = sizes.get(key, 0)
        same = intersections.get((key, ref), 0)
        equal += before
        broken += before - same
        sizes[key] = before + 1
        intersections[key, ref] = same + 1
        original, label = first.setdefault(key, (word, ref))
        if witness is None and label != ref:
            witness = [original, word]
    assert (broken == 0) == (witness is None)
    return dict(pairs=equal, broken=broken, example=witness)


def run():
    for d in range(3, 9):
        words = list(programs(d))
        reference = [out for out, _ in observations(2*d+2, words)]
        for n in range(2, 2*d+2):
            keys = list(observations(n, words))
            yield dict(d=d, n=n, programs=len(words),
                       plain=score(words, (o for o, _ in keys), reference),
                       counter=score(words, keys, reference))
