"""Does the fast code do what it says?   python3 check.py"""
import time; from arms import *
W, n = load(); names = families(W, True); lab = Lab(W, names); F = len(names); rng = np.random.default_rng(1)
# 1. Sampled scores must match the exact ones, and spread as much as luck says.
for tries in (1, 4):
    lb = Lab(W, names, 20, tries); fam = np.repeat(np.arange(F), 40).astype(np.int32); x = rng.normal(size=(len(fam), D)).astype(np.float32); T = 400
    got = lb.test(fam, seeds(5, n=len(fam)), x, T) / (20 * T); true = lb.exam(fam, x, "practice"); print(f"{tries} tries: sampled minus exact {np.mean(got - true):+.5f}, spread {np.std(got - true):.4f}, expected about {np.sqrt((true * (1 - true)).mean() / (20 * T)):.4f} or less")
# 2. Exact scores must match a slow, plain count of every script.
x = rng.normal(size=(F, D)).astype(np.float32); slow = []
for f, name in enumerate(names):
    p = np.exp(x[f].reshape(3, K)); p /= p.sum(1, keepdims=True); rows = sorted(W[name], key=lambda r: hashlib.sha256(("E025 split " + r[0]).encode()).hexdigest())[len(W[name]) // 2:]
    slow.append(np.mean([1 - (1 - sum(p[0, a] * p[1, b] * p[2, c] for a, b, c in np.argwhere(Z))) ** 4 for _, Z in rows]))
print(f"exact scores against a slow count: largest gap {np.abs(lab.exam(np.arange(F, dtype=np.int32), x) - slow).max():.1e}")
# 3. Stopping and starting again must change nothing.
fam = np.repeat(np.arange(F), 30).astype(np.int32); L = len(fam); sd = seeds(7, n=L); h = improver(L, .8); t = time.time(); a = lab.grow(fam, sd, untrained(L), h, 0, 100); t = time.time() - t; b = untrained(L)
for s, e in ((0, 37), (37, 90), (90, 100)): lab.grow(fam, sd, b, h, s, e)
print(f"stopping and restarting changes nothing: {np.array_equal(a, b)}; {L * 100 / t / 1000:.0f} thousand generations a second")
# 4. No line may practise on its own kin, and a solver's practice theorems must never be exam theorems.
who, home, practice = places(names, 2); print("practice never includes kin of the test:", all(OF[names[f]] != k for k, p in zip(who, practice) for f in p), "| halves do not overlap:", all(lab.half[f] < lab.size[f] for f in range(F)))
