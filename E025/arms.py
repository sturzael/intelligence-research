"""What a line of learners can hand down, and the one test they all face. Work is counted in solver tests: one solver trying 20 theorems once."""
from lab import *
WORK = 1_075_200  # solver tests a line may spend before the test
COPIES, KEEP, LIVES, FINAL = 16, 4, 8, 10  # a round: 16 changed copies of the improver, 8 untrained solvers each, 10 final tests a solver, the best 4 copies averaged
WAITS = (10, 30, 100, 300, 1000)
GRID = np.geomspace(.05, 9, 16)


def places(names, per):
    """`per` lines for each kin group. Returns each line's own kin, the families it is tested on, and the unfamiliar ones it practises on."""
    who = [k for k in KIN if any(OF[f] == k for f in names) for _ in range(per)]
    return who, [[i for i, f in enumerate(names) if OF[f] == k] for k in who], [[i for i, f in enumerate(names) if OF[f] != k] for k in who]


def start(L): h = improver(L, .1); h[1::2, 0] = np.log(3.2); return h  # every second line starts bold, the others timid


def descendants(lab, practice, H, step, seed, coin=False, work=WORK):
    """Judge 16 changed copies by the solvers they grow in H generations, on the same families with the same luck. Average the best 4 and go again. coin: pick the 4 by luck.
    Like every arm that keeps changing its improver, it hands down the average over the second half of its work."""
    L = len(practice); h = start(L); rounds = round(work / (COPIES * LIVES * (2 * H + FINAL))); late = []
    for r in range(rounds):
        k = changed(np.repeat(h, COPIES, 0), seeds(seed, H, r, 1, n=L * COPIES), step); won = .5 * np.random.default_rng([seed, H, r, 4]).random((L, COPIES))
        if not coin:
            share = lambda a: np.repeat(a.reshape(L, 1, LIVES), COPIES, 1).reshape(-1); rng = np.random.default_rng([seed, H, r, 2])
            fam = share(np.array([rng.choice(practice[l], LIVES) for l in range(L)], np.int32)); sd = share(seeds(seed, H, r, 3, n=L * LIVES)); x = lab.grow(fam, sd, untrained(len(fam)), np.repeat(k, LIVES, 0), 0, H)
            won = won + lab.test(fam, sd, x, FINAL).reshape(L, COPIES, LIVES).sum(2)
        h = np.take_along_axis(k.reshape(L, COPIES, E), np.argsort(-won, 1)[:, :KEEP, None], 1).mean(1)
        if r >= rounds // 2: late.append(h)
    return np.mean(late, 0, dtype=np.float32)


def own_solving(lab, practice, P, length, step, seed, work=WORK):
    """The improver is kept or lost with the solver it just made. Every `length` generations an untrained solver starts on another family, and only the improver carries over. P versions stay alive."""
    L = len(practice); h = np.repeat(start(L), P, 0); lives = work // (2 * P * length); at = 0; late = []
    for n, stop in enumerate(np.linspace(lives // 2, lives, 21).astype(int)):
        h = lab.lives(practice, seeds(seed, P, length, n, n=L), h, int(stop) - at, length, P, step); at = int(stop)
        if n: late.append(h.reshape(L, P, E).mean(1))
    return np.mean(late, 0, dtype=np.float32)


def search(lab, practice, H, seed, work=WORK, among=None):
    """No learning at all: try fixed improvers, H generations ahead, and keep the best. Unless told otherwise, 16 values of boldness from 0.05 to 9."""
    L = len(practice); c = np.tile(np.concatenate([improver(1, v) for v in GRID]), (L, 1, 1)) if among is None else among; V = c.shape[1]; n = work // (V * (2 * H + FINAL)); won = np.zeros((L, V)); rng = np.random.default_rng([seed, H, 6])
    for at in range(0, n, 32):
        m = min(32, n - at); share = lambda a: np.repeat(a.reshape(L, 1, m), V, 1).reshape(-1); fam = share(np.array([rng.choice(practice[l], m) for l in range(L)], np.int32)); sd = share(seeds(seed, H, 7, at, n=L * m))
        h = np.repeat(c.reshape(L * V, E), m, 0); x = lab.grow(fam, sd, untrained(len(fam)), h, 0, H); won += lab.test(fam, sd, x, FINAL).reshape(L, V, m).sum(2)
    return c[np.arange(L), won.argmax(1)]


def count(lab, practice, H, seed, work=WORK // 10):
    """A rule of thumb with a tenth of the work. Run random scripts, count how often each move at each step is part of a proof, and be bolder with the moves that work more often than average.
    How much bolder, and how bold overall, is searched H generations ahead."""
    L = len(practice); n = work * lab.n // 10; c = np.zeros((L, 42, E), np.float32); strengths = [(k, b) for k in (0, .5, 1, 1.5, 2, 3) for b in (.05, .1, .2, .4, .8, 1.6, 3.2)]
    for l in range(L):
        rng = np.random.default_rng([seed, 90, l]); u = []
        for f in practice[l]:
            m = n // len(practice[l]); s = rng.integers(K, size=(m, 3)); ok = lab.Z[lab.first[f] + rng.integers(lab.half[f], size=m), (s[:, 0] * K + s[:, 1]) * K + s[:, 2]].astype(float)
            r = np.array([[ok[s[:, j] == i].mean() for i in range(K)] for j in range(3)]).reshape(-1); u.append(r / r.mean())
        u = np.log(np.mean(u, 0) + .05); u -= u.mean()
        for i, (k, b) in enumerate(strengths): c[l, i, 0] = np.log(b); c[l, i, 1:] = np.clip(k * u, -4, 4)
    return search(lab, practice, H, seed, work * 9 // 10, c)


def train(lab, practice, bold, length, seed, work=WORK):
    """Hand down the skill instead: one solver keeps learning through the practice families with a fixed boldness, a new family every `length` generations."""
    L = len(practice); x = untrained(L); h = improver(L, bold); rng = np.random.default_rng([seed, 8])
    for r in range(work // (2 * length)): lab.grow(np.array([rng.choice(practice[l]) for l in range(L)], np.int32), seeds(seed, r, 9, n=L), x, h, 0, length)
    return x


def transplant(lab, h, home, seed, x0=None, reps=24, waits=WAITS):
    """The test. Put what each line hands down into 24 fresh starts on every family of its own kin, which it has never practised on. h: its improver. x0: its solver, if that is handed down too.
    Every arm meets the same theorems and the same luck. Returns rows [line, family, exam score at each wait, then the same on exam theorems without a twin]."""
    J = [(l, f) for l in range(len(h)) for f in home[l] for _ in range(reps)]; i = np.array([a for a, _ in J]); fam = np.array([b for _, b in J], np.int32)
    sd = seeds(seed, 9, n=len(J)); H = h[i].copy(); x = untrained(len(J)) if x0 is None else x0[i].copy(); at = 0; e = []; new = []
    for g in waits: lab.grow(fam, sd, x, H, at, g); at = g; e.append(lab.exam(fam, x)); new.append(lab.exam(fam, x, "new"))
    e = np.array(e + new).T; return [[l, lab.names[f], *(None if np.isnan(v) else float(f"{v:.6g}") for v in e[(i == l) & (fam == f)].mean(0))] for l in range(len(h)) for f in home[l]]
