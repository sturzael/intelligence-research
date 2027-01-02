#!/usr/bin/env python3
"""Can a loop improve its improver if it judges improvers by their descendants?  python3 descend.py OUT.json --seed 1 --lines 16
Uses the world from E022. Every line starts with far too little boldness (0.03), so there is something to fix."""
import argparse, json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E022")); import loop; from loop import *
LOW, ROUNDS, GROW = np.log(.03), 20, 30; CHECK = (0, 5, 10, 20)  # one round costs 2 x 30 x 2 + 2 x 3 = 126 solves; Self gets 63 generations of 2 solves


def fresh(L, b): P = np.tile(START, (L, 1)); P[:, -1] = b; return P
def child(F, b, seed): return grow("fixed", F, GROW, seed, fresh(len(F), b), (GROW,))[GROW]


if __name__ == "__main__":
    p = argparse.ArgumentParser(); p.add_argument("out"); p.add_argument("--seed", type=int, required=True); p.add_argument("--lines", type=int, default=16); a = p.parse_args(); L, sd = a.lines, a.seed + 23000
    r = np.random.default_rng([sd, 1]); new = family(r, L); Z = {"start": np.full(L, LOW)}
    b = np.full(L, LOW); c = b.copy()
    for k in range(1, ROUNDS + 1):
        F = family(r, L); step = .6 * r.normal(size=L); t = np.clip(b + step, -5, 1); s = [sd, 31, k]  # a new practice family every round, never the test family
        b = np.where(test(child(F, t, s[2] * 977 + sd), F, s[2] * 991 + sd, 3) > test(child(F, b, s[2] * 977 + sd), F, s[2] * 991 + sd, 3), t, b); c = np.where(r.random(L) < .5, np.clip(c + step, -5, 1), c)
        if k in CHECK: Z[f"descendants {k}"] = b.copy(); Z[f"coin {k}"] = c.copy()
    G = tuple(63 * k for k in CHECK if k)
    for k, P in grow("self", family(r, L), max(G), sd, fresh(L, LOW), G).items():
        if k: Z[f"self {k // 63}"] = P[:, -1]
    for v in (.1, .2, .4, .8): Z[f"set {v}"] = np.full(L, np.log(v))
    R = dict(seed=a.seed, lines=L, boldness={k: np.exp(v).tolist() for k, v in Z.items()}, improve={k: test(child(new, v, sd + 5000), new, sd + 1).tolist() for k, v in Z.items()}); json.dump(R, open(a.out, "w"))
