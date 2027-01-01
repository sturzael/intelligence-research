from collections import Counter


def run():
    keys = list(range(-5, 6))
    centre = sorted(keys, key=abs)
    order = keys.copy()
    hits = Counter()
    for generation in range(4):
        assert sorted(order) == keys
        for split, targets in [('similar', [5, 4, 3]), ('reversed', [-5, -4, -3]),
                               ('uniform', keys), ('train', [4, 4, 5, 3] if generation < 3 else [])]:
            for k in targets:
                yield dict(generation=generation, order=order, split=split, target=k,
                           learned=order.index(k)+1, ascending=keys.index(k)+1,
                           centre=centre.index(k)+1)
                if split == 'train':
                    hits[k] += 1
        order = sorted(order, key=lambda k: -hits[k])
