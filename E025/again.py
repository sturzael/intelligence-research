"""E025 checked again with separate code. Shares no code with lab.py, loop.c, arms.py or score.py, and uses other random numbers.
python3 again.py RAW_FOLDER TABLE_FOLDER ARM...    regrows every solver of the final test for these arms and compares with the published scores
python3 again.py RAW_FOLDER TABLE_FOLDER           only recomputes the predictions from the raw scores"""
import gzip, hashlib, json, re, statistics as st, sys, time
import numpy as np
GROUPS = [["HashMaps", "ExtTreeMaps"], ["UInt", "SInt", "BitVec", "Fin"], ["Logic", "Order"], ["Option", "SmallTypes"], ["Monads", "Iterators", "Range"]]
import os
raw, table, *arms = sys.argv[1:]; REPS, SEED = int(os.environ.get('REPS', 8)), int(os.environ.get('SEED', 987654))


def predictions():
    R = {a: json.load(open(f"{raw}/{a}.json")) for a in ("skill-.05", "look-10", "own-16-10", "search-10", "search-1000")}
    score = {a: {(r[0], r[1]): r[2:7] for r in R[a]["exam"]} for a in R}; lines = {}
    for l, k in enumerate(R["look-10"]["kin"]): lines.setdefault(k, []).append(l)
    fam = {k: sorted({f for (l, f) in score["look-10"] if l in set(v)}) for k, v in lines.items()}
    assert sorted(map(sorted, GROUPS)) == sorted(fam.values()), fam
    def compare(name, a, b, number, keep=lambda i: True):
        groups = []; noise = []
        for k in lines:
            per_line = [st.fmean(number(score[a][l, f]) - number(score[b][l, f]) for f in fam[k]) for i, l in enumerate(lines[k]) if keep(i)]
            groups.append(st.fmean(per_line)); noise.append(st.variance(per_line) / len(per_line))
        m = st.fmean(groups); half = max(2.776 * st.stdev(groups) / 5 ** .5, 2 * sum(noise) ** .5 / 5)
        print(f"{name:55s} {100 * m:+.2f} ({100 * (m - half):+.2f} to {100 * (m + half):+.2f})  {'PASS' if m > half else 'OPPOSITE' if m < -half else 'not settled'}   groups {' '.join(f'{100 * g:+.1f}' for g in groups)}")
    mean = st.fmean
    compare("1 solver .05 minus look 10, five waits", "skill-.05", "look-10", mean); compare("2 search 1000 minus search 10, last minus first", "search-1000", "search-10", lambda s: s[4] - s[0])
    for n, keep in (("", lambda i: True), (" timid only", lambda i: i % 2 == 0), (" bold only", lambda i: i % 2 == 1)): compare("3 look 10 minus own 16-10, five waits" + n, "look-10", "own-16-10", mean, keep)


def theorems():
    """{family: (practice, exam)}, each a list of sets of scripts (numbers 0 to 3374) that prove the theorem."""
    home = {p[2]: p[3] for p in (line.rstrip("\n").split("\t") for line in gzip.open(table + "/picked.tsv.gz", "rt"))}
    out = {}; machine = re.compile(r"(^|\.)(brecOn|recOn|casesOn|below|ndrec|rec|to[A-Z][A-Za-z]*)$")
    for file in ("provable", "rest"):
        for line in gzip.open(f"{table}/{file}.tsv.gz", "rt"):
            name, _, results = line.rstrip("\n").split("\t")
            if machine.search(name) or home[name] not in sum(GROUPS, []): continue
            after = {}
            for r in results.split():
                m = re.match(r"([a-o]+)(\d)(.?)", r); after[m[1]] = "proved" if m[2] == "2" else "moved" if m[2] == "1" else "cheated" if m[3] == "/" else "nothing"
            good = np.zeros(3375, bool)
            for s in range(3375):
                state = ""
                for move in (s // 225, s // 15 % 15, s % 15):
                    r = after.get(state + "abcdefghijklmno"[move], "nothing")
                    if r == "proved": good[s] = True
                    if r in ("proved", "cheated"): break
                    if r == "moved": state += "abcdefghijklmno"[move]
            if good.any(): out.setdefault(home[name], []).append((hashlib.sha256(("E025 split " + name).encode()).hexdigest(), good))
    return {f: ([g for _, g in sorted(v, key=lambda x: x[0])[:len(v) // 2]], [g for _, g in sorted(v, key=lambda x: x[0])[len(v) // 2:]]) for f, v in out.items()}


def regrow(arm, T, reps=REPS):
    r = json.load(open(f"{raw}/{arm}.json")); rng = np.random.default_rng(SEED); got = {}
    start = {"maps": 0, "machine": 1, "logic": 2, "small": 3, "programs": 4}; jobs = [(l, f) for l, k in enumerate(r["kin"]) for f in GROUPS[start[k]] for _ in range(reps)]; n = len(jobs); line = np.array([l for l, _ in jobs])
    big = {f: np.array(T[f][0] + T[f][1], bool) for f in T}; offset = {}; at = 0; stack = []
    for f in big: offset[f] = at; at += len(big[f]); stack.append(big[f])
    Z = np.concatenate(stack); base = np.array([offset[f] for _, f in jobs]); half = np.array([len(T[f][0]) for _, f in jobs]); I = np.array(r["improvers"]); size = np.exp(I[line, :1] + I[line, 1:]); x = np.array(r["solvers"])[line] if r["solvers"] else np.zeros((n, 45))
    def chances(x): w = x.reshape(n, 3, 15); w = np.exp(w - w.max(2, keepdims=True)); return w / w.sum(2, keepdims=True)
    def solved(x, thm, u):
        c = np.cumsum(chances(x), 2); c[:, :, -1] = 2; pick = [(u[:, :, j, None] >= c[:, None, j, :]).sum(2) for j in range(3)]  # u: n, 80, 3
        return Z[thm, pick[0] * 225 + pick[1] * 15 + pick[2]].reshape(n, 20, 4).any(2).sum(1)
    def exam(x):
        p = chances(x); s = (p[:, 0, :, None, None] * p[:, 1, None, :, None] * p[:, 2, None, None, :]).reshape(n, -1); e = np.empty(n)
        for f in T: i = np.array([g == f for _, g in jobs]); e[i] = (1 - (1 - np.clip(s[i] @ np.array(T[f][1], float).T, 0, 1)) ** 4).mean(1)
        return e
    t = time.time(); rows = []
    for g in range(1, 1001):
        thm = np.repeat((base[:, None] + (rng.random((n, 20)) * half[:, None]).astype(int)), 4, 1); u = rng.random((n, 80, 3)); y = x + size * rng.normal(size=(n, 45)); better = solved(y, thm, u) > solved(x, thm, u); x[better] = y[better]
        if g in (10, 30, 100, 300, 1000): rows.append(exam(x))
    mine = np.array(rows); fam = np.array([f for _, f in jobs]); ours = [[np.mean([mine[w][(fam == f)].mean() for f in G]) for G in GROUPS] for w in range(5)]; pub = [[np.mean([np.mean([q[2 + w] for q in r["exam"] if q[1] == f]) for f in G]) for G in GROUPS] for w in range(5)]
    a, b = 100 * np.array(ours), 100 * np.array(pub); z = np.array([[mine[w][i].std() / i.sum() ** .5 for i in [np.isin(fam, G) for G in GROUPS]] for w in range(5)]) * 100 * (1 + reps / 24) ** .5; print(f"{arm:12s} again {' '.join(f'{v:5.1f}' for v in a.mean(1))}   published {' '.join(f'{v:5.1f}' for v in b.mean(1))}   difference {' '.join(f'{v:+.2f}' for v in (a - b).mean(1))} with luck of about {(z ** 2).sum(1).mean() ** .5 / 5:.2f}   ({time.time() - t:.0f} s)", flush=True)


if arms:
    T = theorems(); print({f: (len(a), len(b)) for f, (a, b) in T.items()}, flush=True)
    for a in arms: regrow(a, T)
else: predictions()
