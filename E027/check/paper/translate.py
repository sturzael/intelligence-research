"""From the paper's notation (rounds, fields, phase graph, labels) to the tree notation of Model.lean, as naive.py reads it."""
import paper_slow as P

NAMES = {'any': 'any', 'min': 'min', 'smor': 'most', 'all=': 'all'}


def whole(x):
    assert x.denominator == 1, x
    return int(x)


def to_tree(phase, labels, d):
    """One phase as (stem, 'apart', toInput, toDecision) or (stem, 'fork', net, G, H, toInput, toDecision)."""
    R = len(phase)
    src = {i: (P.lu(phase, phase[i - 1][0], i), phase[i - 1][0]) for i in range(1, R + 1)}
    useful = [i for i in range(1, R + 1) if phase[i - 1][1]]

    def net(i):
        cs = [whole(l[1] * d) for l in labels[i - 1] if l != 'uf']
        return (max(cs) if cs else None, 'uf' in labels[i - 1])

    def guard(g):
        return (whole(g[0] * d), NAMES[g[1]])

    def hops(node):
        """All (round, guard, child) leaving a node of the phase graph."""
        return [(i, g, (i, u)) for i in useful if src[i] == node for g, u in phase[i - 1][1]]

    def path(node):
        """The chain from a node to its only leaf, and the leaf's field."""
        out = []
        while hops(node):
            (i, g, child), = hops(node)
            out.append((net(i), guard(g)))
            node = child
        return out, node[1]

    stem, node = [], (0, 'inp')
    while True:
        h = hops(node)
        if not h:
            return (stem, 'apart', [], [])
        if len(h) == 1:
            i, g, child = h[0]
            if child[1] in P.KEEPS:
                one = [(net(i), guard(g))]
                return (stem, 'apart', one, []) if child[1] == 'inp' else (stem, 'apart', [], one)
            stem.append((net(i), guard(g)))
            node = child
            continue
        (i, g, a), (j, h2, b) = h
        (pa, la), (pb, lb) = path(a), path(b)
        assert {la, lb} == {'inp', 'dec'}, (la, lb)
        if la == 'dec':
            (i, g, pa), (j, h2, pb) = (j, h2, pb), (i, g, pa)
        if i == j:
            return (stem, 'fork', net(i), guard(g), guard(h2), pa, pb)
        return (stem, 'apart', [(net(i), guard(g))] + pa, [(net(j), guard(h2))] + pb)


def to_trees(phases, part, d):
    return [to_tree(phases[name], labels, d) for name, labels in part]
