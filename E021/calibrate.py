#!/usr/bin/env python3
"""Scripted workers, no AI and no cost. Is there room to improve, and does each kind of knowledge matter?  python3 -I calibrate.py"""
import random, sys
import numpy as np  # only calibration needs numpy
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent)); from machine import *


def table(H, cand):
    """Score of every possible machine (rows) at every candidate setting (columns)."""
    X = np.array([[int(x) for x in c] for c in cand]); g = lambda k: np.array([k(h) for h in H])[:, None]; col = lambda k: X.T[g(k)[:, 0]]
    near = lambda v, o, top, mid: np.where(v == o, top, np.where((v - o) % 2 == 1, mid, 0))
    return (np.where(col(lambda h: IX[h["pair"][1]]) == (col(lambda h: IX[h["pair"][0]]) + g(lambda h: h["shift"])) % 4, 30, 0) + near(col(lambda h: IX[h["fixed"]]), g(lambda h: h["best"]), 20, 8)
            + near(col(lambda h: IX[h["free"][0]]), g(lambda h: h["own"][0]), 25, 10) + near(col(lambda h: IX[h["free"][1]]), g(lambda h: h["own"][1]), 25, 10)).astype(np.float32)


def play(M, ask, rng, laws=None):
    """Weighs every machine consistent with what it believes, tests where they disagree most, hands in the best average."""
    H, cand, V = (lambda H: (H, CAND, table(H, CAND)))(hyps(laws)) if laws else FULL; logw = np.zeros(len(H))
    for i in range(TESTS):
        w = np.exp(logw - logw.max()); w /= w.sum(); m = w @ V; c = int(np.argmax(w @ (V * V) - m * m)); logw -= np.minimum((V[:, c] - ask(cand[c], i + 1)) ** 2 / (2 * (NOISE + .3) ** 2), 60)
    w = np.exp(logw - logw.max()); S = rng.choices(H, w.tolist(), k=60); tops = sorted({best(h) for h in S}); return max(tops, key=lambda c: sum(value(h, c) for h in S))


def best(h):
    x = {d: 0 for d in DIALS}; x[h["fixed"]] = h["best"]; x[h["pair"][1]] = h["shift"]; x.update(zip(h["free"], h["own"])); return "".join(str(x[d]) for d in DIALS)


def hyps(laws):
    from itertools import permutations
    if laws: return [dict(laws, own=[i, j]) for i in range(4) for j in range(4)]
    return [dict(dead=[a], pair=[p, q], shift=s, fixed=f, best=b, free=sorted(set(DIALS) - {a, p, q, f}), own=[i, j]) for a, p, q, f in permutations(DIALS, 4) if p < q for s in range(4) for b in range(4) for i in range(4) for j in range(4)]


IX = {d: i for i, d in enumerate(DIALS)}; CAND = ["".join(random.Random(i).choices("0123", k=6)) for i in range(150)]; FULL = (lambda H: (H, CAND, table(H, CAND)))(hyps(None))


def climb(M, ask, rng):
    """No knowledge: change one dial at a time and keep what helps."""
    s = [rng.choice("0123") for _ in range(6)]; top = ask("".join(s), 1)
    for i in range(2, TESTS + 1):
        t = s[:]; d = rng.randrange(6); t[d] = rng.choice([x for x in "0123" if x != s[d]]); y = ask("".join(t), i)
        if y > top: s, top = t, y
    return "".join(s)


def mean(f, kind, N): return sum(f(l, machine(l, kind, n), random.Random(f"{l}{n}{kind}")) for l in range(N) for n in range(2)) / (2 * N)
def go(p): return lambda l, M, r: value(M, p(l, M, lambda s, i: reading(M, s, i), r))
W = {"random guess": go(lambda l, M, ask, r: "".join(r.choice("0123") for _ in range(6))), "one dial at a time": go(lambda l, M, ask, r: climb(M, ask, r)),
     "knows the structure, not the laws": go(lambda l, M, ask, r: play(M, ask, r)), "trusts the old laws": go(lambda l, M, ask, r: play(M, ask, r, family(l))), "knows the true laws": go(lambda l, M, ask, r: play(M, ask, r, {k: v for k, v in M.items() if k not in ("own", "noise")}))}
if __name__ == "__main__":
    print(f"{'average final score, out of 100':36s}" + "".join(f"{k:>9s}" for k in ("same", "changed", "other")))
    for k, f in W.items(): print(f"{k:36s}" + "".join(f"{mean(f, c, 25 if 'structure' in k else 200):9.1f}" for c in ("same", "changed", "other")), flush=True)
