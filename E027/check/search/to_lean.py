"""Writes the algorithms found by the search as Lean terms over ../Model.lean (examples.lean), so that others can use them. Lean only checks here that the terms are well formed, not what they do."""
import re
from witness import parse, legal
net = lambda w: f'⟨{"none" if w[0] is None else f"some {w[0]}"}, {"true" if w[1] else "false"}⟩'
grd = lambda g: f'⟨{g[0] // 2 if g[1] == "most" else g[0]}, .{g[1]}⟩'
def path(P): return f'.last {net(P[0][0])} {grd(P[0][1])}' if len(P) == 1 else f'.more {net(P[0][0])} {grd(P[0][1])} ({path(P[1:])})'
opt = lambda P: f'(some ({path(P)}))' if P else 'none'
def phase(ph):
    s = f'.apart {opt(ph[2])} {opt(ph[3])}' if ph[1] == 'apart' else f'.fork {net(ph[2])} {grd(ph[3])} {grd(ph[4])} {opt(ph[5])} {opt(ph[6])}'
    for w, g in reversed(ph[0]): s = f'.stem {net(w)} {grd(g)} ({s})'
    return s
L = open('final/witness.out').read().splitlines(); out = ['import Model', 'namespace Machines', '/-! Algorithms found by search.cpp and confirmed by the separate evaluators (final/witness.out). Each list runs once and is then followed by `.apart none none` for ever. -/']
for i in range(0, len(L), 2):
    mode, rest = L[i].split(' ', 1); d = int(re.search(r'd=(\d+)', rest)[1]); m, n = map(int, re.findall(r'(\d+) machines', rest)[:2]); assert 'CONFIRMED' in rest
    alg = parse(list(map(int, L[i + 1].split()[2:]))); assert legal(d, alg)
    what = {'agree': f'{n} machines can disagree, {m} cannot', 'term': f'{n} machines can hang, {m} cannot', 'cons': f'{n} machines can hang, {m} neither hang nor disagree'}[mode]
    out += [f'/-- d = {d}: {what}. -/', f'def {mode}_d{d}_m{m}_n{n} : List Phase :=\n  [' + ',\n   '.join(phase(p) for p in alg) + ']']
out.append('end Machines'); open('examples.lean', 'w').write('\n'.join(out) + '\n'); print(len(L) // 2, 'examples')
