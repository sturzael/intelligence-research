"""All maximal chains of guards for a given d, as arguments for ./closure."""
import sys
def chains(d):
    out = set()
    for sel in ('min', 'smor'):
        grid = lambda i, p: p != 1 or sel == 'min' or i % 2 == 0          # smor needs half its share to fit d
        def walk(i, p, acc):
            acc = acc + ([(i, p)] if grid(i, p) else [])
            if (i, p) == (d - 1, 2):
                if sel == 'min' or any(q == 1 for _, q in acc): out.add((sel, tuple(acc)))
                return
            if i < d - 1: walk(i + 1, p, acc)
            if p < 2: walk(i, p + 1, acc)
        if d > 1: walk(1, 0, [])
    if d == 1: out.add(('min', ()))
    return [['0/1:any'] + [f'{i}/{d}:{("any", sel, "all")[p]}' for i, p in ch] for sel, ch in sorted(out)]
if __name__ == '__main__':
    for c in chains(int(sys.argv[1])): print(' '.join(c))
