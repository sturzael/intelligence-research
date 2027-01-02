#!/usr/bin/env python3
"""Checks the exact numbers in Watch.lean by trying every pair of small loops. Nothing here is used by the proofs.  python3 check.py  (needs numpy)
A loop with N memories is a run-up, then laps, N memories at most. Its scores are all that matter."""
import itertools, math
import numpy as np


def loops(N, levels, T):
    """Every score history, to generation T, that a loop with N memories can produce using these score levels."""
    out = set()
    for lap in range(1, N + 1):
        tail = N - lap
        for s in itertools.product(range(levels), repeat=N): out.add(tuple(s[t] if t < N else s[tail + (t - tail) % lap] for t in range(T)))
    return np.array(sorted(out), np.int8)


def longest_doubt(keys, answer):
    """One more than the longest history, among rows of `keys`, that is shared by two pairs with different answers."""
    h = 0; T = keys.shape[1]; code = np.zeros(len(keys), np.int64)
    while True:
        u, code = np.unique(code, return_inverse=True); yes = np.bincount(code, answer); n = np.bincount(code)
        if not ((yes > 0) & (yes < n)).any(): return h
        code = code * 4096 + keys[:, h]; h += 1


for N, levels in ((1, 2), (2, 4), (3, 4), (3, 6), (4, 4)):
    T = N * (N - 1) + 2 * N + 2; H = loops(N, levels, T); a, b = np.divmod(np.arange(len(H) ** 2), len(H)); A, B = H[a], H[b]; never = (B <= A).all(1)
    scores = longest_doubt(A.astype(np.int64) * levels + B, never); verdicts = longest_doubt((np.sign(A - B) + 1).astype(np.int64), never)
    first = np.where((B <= A).all(1), 0, (B > A).argmax(1) + 1); rises = (np.diff(H, axis=1) >= 0).all(1); leader = first[rises[a]].max()
    print(f"{N} memories, {levels} score levels, {len(a):,} pairs | scores {scores} (2N-1 = {2 * N - 1}) | verdicts {verdicts} (N(N-1)+1 = {N * (N - 1) + 1}) | leader never slips {leader} (N = {N})")
