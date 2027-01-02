"""Runs of E028.   python3 run.py rounds WORLD ARM | editors WORLD EDITOR | transfer WORLD | inherit     [--pilot] [--lines N]     Results go to raw/ (pilot: pilot/raw/).
WORLD same: a label means the same edit at both levels. WORLD shuffled: when a METHOD is edited, each label means a different edit, drawn once per line.
ARM (who edits the method): fixed = the untrained method. self = its own newest version. peer = the newest version of the next line. success = a hand-made method that likes to imitate successes. coin = the untrained method, and luck decides what is kept."""
import argparse, json, time; from world import *
JUDGE = (8, 60, 20, 50); EDITS, ROUNDS = 30, 8    # a method is judged by 8 untrained solvers, 60 edits each, trials of 20 attempts, 50 final attempts. 30 edits a round
WAITS = (0, 10, 30, 100, 300, 1000)
p = argparse.ArgumentParser(); p.add_argument("what"); p.add_argument("args", nargs="*"); p.add_argument("--pilot", action="store_true"); p.add_argument("--lines", type=int, default=40); p.add_argument("--seed", type=int, default=28); a = p.parse_args()
lab = Lab(a.pilot); per = a.lines; who = [g for g in lab.groups for _ in range(per)]; L = len(who); S = a.seed; t0 = time.time()
n = int(np.lcm.reduce([len(lab.away(g)) for g in lab.groups])); fams = np.array([np.tile(lab.away(g), n // len(lab.away(g))) for g in who], np.int32)   # a line practises only on families of the other kin groups
out = HERE / ("pilot/raw" if a.pilot else "raw"); out.mkdir(parents=True, exist_ok=True)


def shuffled():
    """One derangement of the nine labels per line."""
    r = np.random.default_rng([S, 99]); q = []
    while len(q) < L:
        v = r.permutation(OPS)
        if (v != np.arange(OPS)).all(): q.append(v)
    return np.array(q)
names = {"same": np.tile(np.arange(OPS), (L, 1)), "shuffled": shuffled()}


def jobs(R): J = [(l, f) for l in range(L) for f in lab.home(who[l]) for _ in range(R)]; return np.array([l for l, _ in J]), np.array([f for _, f in J], np.int32)
def per_line(l, v): return [float(f"{v[l == i].mean():.6g}") for i in range(L)]   # every family of a group counts the same, as each has R jobs
def quality(M, edits=60, R=24, key=5):
    """What a method is worth at improving solvers: grow untrained solvers on each family of the line's own kin group, then sit the exam half."""
    l, fam = jobs(R); x, _ = lab.grow_solvers(fam, seeds(S, key, n=len(l)), edits, 20, M[l], blank(len(l))); return per_line(l, lab.exam(fam, seeds(S, key, 2, n=len(l)), 300, x))
def success():
    M = blank(L); M["w"][:, 0, 1] = 2; M["on"][:, 0, 1] = 1; return M
def pack(M): return [[[int(c), int(o), float(f"{M['w'][l, c, o]:.6g}")] for c, o in np.argwhere(M["on"][l])] for l in range(len(M))]
def unpack(rows):
    M = blank(len(rows))
    for l, r in enumerate(rows):
        for c, o, w in r: M["w"][l, c, o] = w; M["on"][l, c, o] = 1
    return M
def save(name, **k): json.dump(dict(lines=per, seed=S, groups=lab.groups, kin=who, families=lab.names, **k), open(out / (name + ".json"), "w")); print(name, f"{time.time() - t0:.0f} s", flush=True)
def evolved(world, arm, rnd): r = json.load(open(out / f"rounds-{world}-{arm}.json")); assert r["lines"] == per and r["seed"] == S; return unpack(r["methods"][rnd - 1])


if a.what == "rounds":
    world, arm = a.args; y = blank(L); q = [quality(y)]; far = [quality(y, 300, 8, 6)]; kept = []; work = np.zeros(L)
    for g in range(ROUNDS):
        M = dict(fixed=blank(L), coin=blank(L), success=success(), self=y.copy(), peer=np.roll(y.reshape(-1, per), 1, 1).reshape(-1).copy())[arm]
        y, w = lab.grow_methods(fams, seeds(S, 21, g, n=L), EDITS, JUDGE, M, y, int(arm == "coin"), names[world]); work += w; q.append(quality(y)); kept.append(pack(y))
    far.append(quality(y, 300, 8, 6)); save(f"rounds-{world}-{arm}", quality=q, quality300=far, work=sorted(set(work.tolist())), methods=kept)
elif a.what == "editors":   # the swap: identical untrained methods, the same tasks and luck, and only the editor differs
    world, editor = a.args; M = dict(untrained=lambda: blank(L), success=success, self=lambda: evolved(world, "self", ROUNDS), peer=lambda: np.roll(evolved(world, "self", ROUNDS).reshape(-1, per), 1, 1).reshape(-1).copy())[editor](); q = []
    for rep in range(3): y, w = lab.grow_methods(fams, seeds(S, 31, rep, n=L), EDITS, JUDGE, M, blank(L), 0, names[world]); q.append(quality(y))
    save(f"editors-{world}-{editor}", quality=q, work=sorted(set(w.tolist())))
elif a.what == "transfer":   # many random methods: is the one that improves solvers best also the one that improves methods best?
    world, = a.args; r = np.random.default_rng([S, 41]); M = blank(L)
    for l in range(L):
        for _ in range(r.integers(1, 13)): c, o = r.integers(20), r.integers(OPS); M["w"][l, c, o] = 2 * r.normal(); M["on"][l, c, o] = 1
    first = [quality(M, key=50 + k) for k in range(2)]; second = []
    for rep in range(4): y, _ = lab.grow_methods(fams, seeds(S, 42, rep, n=L), EDITS, JUDGE, M, blank(L), 0, names[world]); second.append(quality(y, key=60 + rep))
    save(f"transfer-{world}", solving=first, editing=second, methods=pack(M))
elif a.what == "inherit":   # what to hand down, at equal work
    half = ROUNDS // 2; Mh, Mf = evolved("same", "self", half), evolved("same", "self", ROUNDS); one = json.load(open(out / "rounds-same-self.json"))["work"][0] / ROUNDS; W = int(one * ROUNDS); none = blank(L)
    def train(M, work, key, life=200):   # one solver keeps learning, a new practice family every `life` edits
        x = blank(L); r = np.random.default_rng([S, key])
        for k in range(work // (40 * life)): x, _ = lab.grow_solvers(np.array([r.choice(fams[l]) for l in range(L)], np.int32), seeds(S, key, k, n=L), life, 20, M, x)
        return x
    X = {"none": none, "half, by untrained": train(none, W // 2, 71), "half, by evolved": train(Mh, W // 2, 71), "full, by untrained": train(none, W, 72)}; R = {}
    for name, M, x0 in [("neither", none, "none"), ("method", Mf, "none"), ("solver", none, "full, by untrained"), ("both", Mh, "half, by evolved"), ("switch back", none, "half, by evolved"),
                        ("swap: old solver, new method", Mh, "none"), ("swap: new solver, old method", none, "half, by untrained"), ("swap: new solver, new method", Mh, "half, by untrained")]:
        l, fam = jobs(24); x = X[x0][l].copy(); at = 0; e = []
        for i, w in enumerate(WAITS):
            if w > at: x, _ = lab.grow_solvers(fam, seeds(S, 73, i, n=len(l)), w - at, 20, M[l], x); at = w
            e.append(per_line(l, lab.exam(fam, seeds(S, 74, n=len(l)), 300, x)))
        R[name] = e; print(f"{name:32s}", " ".join(f"{100 * np.mean(v):5.1f}" for v in e), flush=True)
    save("inherit", waits=WAITS, work=W, scores=R)
