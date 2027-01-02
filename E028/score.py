"""Score E028.   python3 score.py [raw]   Same rule as E025: every kin group gives one number, and the range is the wider of what the groups and the luck of the lines allow."""
import json, sys; from pathlib import Path; import numpy as np
D = Path(sys.argv[1] if len(sys.argv) > 1 else "raw"); R = lambda n: json.load(open(D / (n + ".json"))); T95 = {3: 4.303, 5: 2.776}
a = R("rounds-same-fixed"); G = len(a["groups"]); per = a["lines"]


def judge(d):
    """d: one number per line, in points."""
    x = np.asarray(d, float).reshape(G, per); g = x.mean(1); m = g.mean(); luck = 2 * np.sqrt((x.var(1, ddof=1) / per).sum()) / G; r = max(T95[G] * g.std(ddof=1) / G ** .5, luck)
    return m, m - r, m + r, g, "PASS" if m > r else "OPPOSITE" if m < -r else "not settled"
def show(name, d): j = judge(d); print(f"{name:78s} {j[0]:+6.2f} ({j[1]:+.2f} to {j[2]:+.2f})  groups {' '.join(f'{v:+.1f}' for v in j[3])}  {j[4]}"); return j
late = lambda w, arm: 100 * np.mean(R(f"rounds-{w}-{arm}")["quality"][5:9], 0)   # the last four of eight rounds


if __name__ == "__main__":
    print("How good the method is at improving untrained solvers on unfamiliar families, percent of exam theorems proved after 60 edits\nworld     editor    round 0     1     2     3     4     5     6     7     8   work per line")
    for w in ("same", "shuffled"):
        for arm in ("fixed", "self", "peer", "success", "coin"):
            if (D / f"rounds-{w}-{arm}.json").exists(): r = R(f"rounds-{w}-{arm}"); print(f"{w:9s} {arm:10s}", " ".join(f"{100 * np.mean(q):5.1f}" for q in r["quality"]), "   ", *[int(v) for v in r["work"]])
    print("\nPREDICTIONS"); ed = lambda w, e: 100 * np.mean(R(f"editors-{w}-{e}")["quality"], 0)
    show("1 same meaning: self minus fixed, rounds 5 to 8", late("same", "self") - late("same", "fixed"))
    show("2 (self minus fixed) in the same world, minus the same in the shuffled world", late("same", "self") - late("same", "fixed") - late("shuffled", "self") + late("shuffled", "fixed"))
    show("3 swap, same meaning: evolved editor minus untrained editor, on fresh methods", ed("same", "self") - ed("same", "untrained"))
    def corr(w, lines=None):
        r = R(f"transfer-{w}"); x, y = np.array(r["solving"]), np.array(r["editing"])
        def within(v): v = v.reshape(len(v), G, per); return (v - v.mean(2, keepdims=True)).reshape(len(v), -1)   # compare methods only with others tested on the same families
        x, y = within(x), within(y); c = lambda u, v: np.corrcoef(u, v)[0, 1]; raw = c(x.mean(0), y.mean(0)); rel = lambda v: (lambda a: 2 * a / (1 + a))(c(v[::2].mean(0), v[1::2].mean(0)))
        b = [c(x.mean(0)[i], y.mean(0)[i]) for i in np.random.default_rng(1).integers(x.shape[1], size=(4000, x.shape[1]))]; return raw, np.percentile(b, [2.5, 97.5]), rel(x), rel(y), np.array(b)
    c = {w: corr(w) for w in ("same", "shuffled")}
    for w, v in c.items(): print(f"  {w}: does skill at improving solvers go with skill at improving methods? correlation {v[0]:+.2f} ({v[1][0]:+.2f} to {v[1][1]:+.2f}), reliabilities {v[2]:.2f} and {v[3]:.2f}, corrected for noise {v[0] / np.sqrt(max(v[2] * v[3], 1e-9)):+.2f}")
    d = c["same"][4] - c["shuffled"][4]; lo, hi = np.percentile(d, [2.5, 97.5]); print(f"4 correlation, same minus shuffled {c['same'][0] - c['shuffled'][0]:+.2f} ({lo:+.2f} to {hi:+.2f})  {'PASS' if lo > 0 else 'OPPOSITE' if hi < 0 else 'not settled'}")
    I = R("inherit"); s = {k: 100 * np.array(v) for k, v in I["scores"].items()}; W = I["waits"]
    show("5 inherited solver minus inherited method, mean of 10 to 1,000 edits", (s["solver"] - s["method"])[1:].mean(0))
    show("6 new method minus old method on the inherited solver, after 1,000 (predicted below 0)", -(s["swap: new solver, new method"] - s["swap: new solver, old method"])[5])
    print("\nALSO LOOKED AT, no prediction")
    show("same meaning: self minus peer", late("same", "self") - late("same", "peer")); show("same meaning: peer minus fixed", late("same", "peer") - late("same", "fixed")); show("same meaning: hand-made editor minus self", late("same", "success") - late("same", "self")); show("same meaning: fixed minus coin", late("same", "fixed") - late("same", "coin"))
    show("noise floor: fixed (shuffled) minus fixed (same), which differ only by luck", late("shuffled", "fixed") - late("same", "fixed")); show("shuffled meaning: fixed minus peer", late("shuffled", "fixed") - late("shuffled", "peer"))
    show("swap, same meaning: hand-made editor minus evolved editor", ed("same", "success") - ed("same", "self")); show("swap, same meaning: peer's editor minus own", ed("same", "peer") - ed("same", "self")); show("swap, shuffled meaning: evolved editor minus untrained editor", ed("shuffled", "self") - ed("shuffled", "untrained"))
    show("shuffled meaning: self minus fixed, rounds 5 to 8", late("shuffled", "self") - late("shuffled", "fixed")); show("same meaning, final methods used for 300 edits: self minus fixed", 100 * (np.array(R("rounds-same-self")["quality300"][1]) - R("rounds-same-fixed")["quality300"][1]))
    q = 100 * np.array(R("rounds-same-self")["quality"]); show("self, same meaning: gain of rounds 1 to 4 minus gain of rounds 5 to 8", (q[4] - q[0]) - (q[8] - q[4]))
    print("\nWhat to hand down, at equal work. Percent of exam theorems proved after growing for\n" + " " * 34 + "".join(f"{w:7d}" for w in W))
    for k, v in s.items(): print(f"{k:34s}" + "".join(f"{x.reshape(G, per).mean():7.1f}" for x in v))
    for i in (1, 3, 5): show(f"both minus solver, after {W[i]}", (s["both"] - s["solver"])[i]); show(f"switch back minus solver, after {W[i]}", (s["switch back"] - s["solver"])[i])
    for i in (1, 5): show(f"interaction (both new together beyond the two alone), after {W[i]}", (s["swap: new solver, new method"] - s["swap: new solver, old method"] - s["swap: old solver, new method"] + s["neither"])[i])
