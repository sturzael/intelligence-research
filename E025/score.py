"""Score a run.   python3 score.py RAW_FOLDER   Every arm met the same theorems with the same luck, so arms are compared line by line."""
import glob, json, sys
import numpy as np
from lab import KIN, OF
T95 = {3: 4.303, 5: 2.776}  # Student's t for 3 or 5 numbers. The usual 1.96 is only right for many.


def read(folder):
    D = {}
    for f in sorted(glob.glob(folder + "/*.json")):
        r = json.load(open(f)); assert r["arm"] not in D, "two files for " + r["arm"]; D[r["arm"]] = r
    a = next(iter(D.values()))
    for r in D.values():
        assert all(r[k] == a[k] for k in ("families", "kin", "waits", "seed", "pilot")), r["arm"] + " is from another run"
        assert [q[:2] for q in r["exam"]] == [q[:2] for q in a["exam"]], r["arm"] + " has other rows"
    fam = a["families"]; X = {k: {f: np.array([q[2:] for q in r["exam"] if q[1] == f], float) for f in fam} for k, r in D.items()}  # X[arm][family][line, wait]; waits 5 to 9 are theorems without a twin
    return D, X, a["waits"], [[f for f in fam if OF[f] == k] for k in KIN if any(OF[f] == k for f in fam)]


def judge(X, groups, a, b, waits, lines=slice(None)):
    """A minus B. `waits` is a list of (wait, weight). Each kin group gives one number: average its lines, then its families. The result is the average of the groups.
    The range is the wider of two: what the spread between the groups allows, and what the luck of the lines could do by itself."""
    d = lambda f: sum(w * (X[a][f][lines, i] - X[b][f][lines, i]) for i, w in waits)
    x = [np.mean([d(f) for f in G], 0) for G in groups]; g = np.array([v.mean() for v in x]); m = g.mean(); n = len(g)
    luck = 2 * np.sqrt(sum(v.var(ddof=1) / len(v) for v in x)) / n; r = max(T95[n] * g.std(ddof=1) / n ** .5, luck)
    word = "PASS" if m > r else "OPPOSITE" if m < -r else "not settled" + (", true of these families only" if m > luck else ", opposite on these families only" if m < -luck else "")
    return 100 * m, 100 * (m - r), 100 * (m + r), 100 * g, word


ALL = [(i, .2) for i in range(5)]; FIRST, LAST = [(0, 1)], [(4, 1)]; GROWTH = [(4, 1), (0, -1)]; NEW = [(i, .2) for i in range(5, 10)]  # five waits averaged, the first, the last, last minus first, theorems without a twin


def show(name, j): print(f"{name:88s} {j[0]:+6.1f} ({j[1]:+.1f} to {j[2]:+.1f})  groups {' '.join(f'{v:+.1f}' for v in j[3])}  {j[4]}")


if __name__ == "__main__":
    D, X, W, G = read(sys.argv[1]); mean = lambda a, i, lines=slice(None): 100 * np.mean([np.mean([np.nanmean(X[a][f][lines][:, i]) for f in g]) for g in G])
    print(f"{sum(map(len, G))} families in {len(G)} kin groups, {len(next(iter(D.values()))['kin'])} lines. Percent of exam theorems proved after growing for\narm        " + "".join(f"{w:7d}" for w in W) + "   mean  no twin   timid    bold")
    for a in sorted(D, key=lambda a: -mean(a, slice(0, 5))):
        print(f"{a:11s}" + "".join(f"{mean(a, i):7.1f}" for i in range(5)) + f"{mean(a, slice(0, 5)):7.1f}{mean(a, slice(5, 10)):9.1f}{mean(a, slice(0, 5), slice(0, None, 2)):8.1f}{mean(a, slice(0, 5), slice(1, None, 2)):8.1f}")
    plan = json.load(open("comparisons.json")); span = dict(all=ALL, first=FIRST, last=LAST, growth=GROWTH, new=NEW)
    for kind in ("predictions", "also"):
        print("\n" + dict(predictions="PREDICTIONS, written down before the run", also="ALSO LOOKED AT, no prediction")[kind])
        for p in plan[kind]:
            if p["a"] not in X or p["b"] not in X: print("missing arm:", p); continue
            for w in p["waits"]: show(f"{p['a']} minus {p['b']}, {dict(all='five waits averaged', first=f'after {W[0]}', last=f'after {W[-1]}', growth=f'after {W[-1]} minus after {W[0]}', new='theorems without a twin')[w]}", judge(X, G, p["a"], p["b"], span[w]))
            if p.get("starts"):
                for s, n in ((0, "timid"), (1, "bold")): show(f"   only the {n} starters", judge(X, G, p["a"], p["b"], span[p["waits"][0]], slice(s, None, 2)))
