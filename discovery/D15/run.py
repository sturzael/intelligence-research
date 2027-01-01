from collections import defaultdict

from ring_observations import programs, observe


def measure(groups, tag):
    errors, first = 0, None
    for group in groups.values():
        by_tag = {}
        for count, (size, example) in group.items():
            key = tag(count)
            if key in by_tag:
                previous, other = by_tag[key]
                errors += previous*size
                if first is None:
                    first = [other, example]
                by_tag[key] = (previous+size, other)
            else:
                by_tag[key] = (size, example)
    return dict(errors=errors, example=first)


def run():
    for d in range(3, 10):
        words = [(w, w.count('L')-w.count('R')) for w in programs(d)]
        for n in range(d, 2*d+2):
            groups = defaultdict(dict)
            for w, count in words:
                outcomes = groups[observe(n, w)]
                val = outcomes.setdefault(count, [0, w])
                val[0] += 1
            yield dict(d=d, n=n, programs=len(words),
                       needed=max(map(len, groups.values())),
                       sign=measure(groups, lambda k: k < 0),
                       parity=measure(groups, lambda k: k%2),
                       plain=measure(groups, lambda k: 0))
