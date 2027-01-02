#!/usr/bin/env python3
"""A self-improvement loop in plain code, no AI model.  python3 loop.py OUT.json --seed 1 --lines 64 [--arms ...]
SOLVER: finds a hidden point with 300 guesses, by random steps. IMPROVER: the settings that steer the solver's steps, plus the
size of the changes it makes to itself ('boldness'). Each generation the improver proposes a changed copy of itself, both are
tried on the same fresh problems, and the better one usually stays."""
import argparse, json, os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1"); import numpy as np
D, GUESSES, PRACTICE, SAVED = 12, 300, 6, (0, 10, 30, 100, 300)
N = D + 3  # improver: log step for each direction, learning speed, log-odds of moving each direction, boldness
START = np.r_[np.full(D, 2.0), -3.0, 2.0, np.log(.2)]


def family(rng, L):  # how steep each direction is: the same spread for every family, in a different order
    s = np.tile(np.linspace(-1, 1, D), (L, 1)); return rng.permuted(s, axis=1)


def changed(rng, F):  # six of the twelve directions swap steepness
    F = F.copy()
    for f in F: i = rng.choice(D, 6, replace=False); f[i] = f[np.roll(i, 1)]
    return F


def solve(P, steep, rng_seed):
    """P: improvers [L, N]; steep: [L, D]. Returns mean log10 improvement over PRACTICE problems. Same seed = same problems and luck."""
    rng = np.random.default_rng(rng_seed); L = len(P); sh = (L, PRACTICE, D); k = 10 ** steep[:, None, :]; goal = rng.normal(size=sh) * 3
    x = np.zeros(sh); f0 = f = (k * (x - goal) ** 2).sum(-1); lg = np.broadcast_to(P[:, None, :D], sh).copy(); speed = np.exp(np.clip(P[:, D], -8, 1))[:, None, None]; q = 1 / (1 + np.exp(-np.clip(P[:, D + 1], -20, 20)))[:, None, None]
    for _ in range(GUESSES):
        m = rng.random(sh) < q; y = x + m * np.exp(np.clip(lg, -12, 6)) * rng.normal(size=sh); g = (k * (y - goal) ** 2).sum(-1); ok = (g < f)[..., None]
        x = np.where(ok, y, x); f = np.minimum(f, g); lg = lg + m * speed * np.where(ok, 1.0, -.25)
    return (np.log10(f0) - np.log10(f + 1e-30)).mean(1)


def propose(P, rng, own):
    """own: the improver also changes its own boldness, and uses the new value at once."""
    C = P.copy()
    if own: C[:, -1] = np.clip(C[:, -1] + .3 * rng.normal(size=len(P)), -5, 1)
    C[:, :-1] += np.exp(C[:, -1:]) * rng.normal(size=(len(P), N - 1)); return C


def grow(arm, F, gens, seed, P0=None, saved=SAVED):
    L = len(F); rng = np.random.default_rng([seed, 7]); P = np.tile(START, (L, 1)) if P0 is None else P0.copy(); base = P.copy(); out = {0: P.copy()}
    for g in range(1, gens + 1):
        if arm != "frozen":
            C = propose(base if arm == "restart" else P, rng, arm in ("self", "random")); s = [seed, 11, g]; a, b = solve(P, F, s), solve(C, F, s)
            keep = rng.random(L) < .5 if arm == "random" else b > a; P = np.where(keep[:, None], C, P)
        if g in saved: out[g] = P.copy()
    return out


def test(P, F, seed, n=20): return np.mean([solve(P, F, [seed, 13, i]) for i in range(n)], 0)


if __name__ == "__main__":
    p = argparse.ArgumentParser(); p.add_argument("out"); p.add_argument("--seed", type=int, required=True); p.add_argument("--lines", type=int, default=64); a = p.parse_args(); L, sd = a.lines, a.seed
    r = np.random.default_rng([sd, 1]); F = family(r, L); K = dict(same=F, changed=changed(r, F), other=family(r, L)); R = dict(seed=sd, lines=L, solve={}, improve={}, boldness={}); B = {}
    for arm in ("frozen", "random", "restart", "fixed", "self"):
        B[arm] = grow(arm, F, max(SAVED), sd)
        for g, P in B[arm].items():
            R["boldness"][f"{arm} {g}"] = np.exp(P[:, -1]).tolist()
            for k in K: R["solve"][f"{arm} {g} {k}"] = test(P, K[k], sd).tolist()
    # The recursive test. Transplant ONLY the part that improves the improver (boldness) into an untrained improver, in an unfamiliar family, for 30 generations.
    def late(b, tag): Q = np.tile(START, (L, 1)); Q[:, -1] = b; R["improve"][tag] = test(grow("fixed", K["other"], 30, sd + 5000, Q, (30,))[30], K["other"], sd + 1).tolist()
    for g, P in B["self"].items(): late(P[:, -1], f"self {g}")
    for g, P in B["random"].items(): late(P[:, -1], f"random {g}")
    for b in (.03, .1, .2, .4, .8, 1.6): late(np.log(b), f"set {b}")
    json.dump(R, open(a.out, "w"))
