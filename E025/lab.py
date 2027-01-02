"""The world: real theorems from Lean's own library, a solver that guesses proofs, and the compiled loop that changes it."""
import ctypes, glob, gzip, hashlib, os, random, re, subprocess
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
MOVES = "simp simp_all simp_defs omega rfl decide grind cases_var cases_hyp induct_first induct_last ext split constructor unfold".split()
K = len(MOVES); D = 3 * K; E = 1 + D
MACHINE_MADE = re.compile(r"(^|\.)(brecOn|recOn|casesOn|below|ndrec|rec|to[A-Z][A-Za-z]*)$")  # names Lean writes itself, not statements anyone set out to prove

# Families that share ideas are kin. An "unfamiliar" family always comes from different kin.
KIN = dict(sequences=["List", "Array", "Vector", "AssocLists"], maps=["HashMaps", "ExtHashMaps", "TreeMaps", "ExtTreeMaps"], machine=["UInt", "SInt", "BitVec", "Fin"], numbers=["Nat", "Int", "Rat"],
           logic=["Logic", "Order"], small=["Option", "SmallTypes"], programs=["Monads", "Iterators", "Range"], solvers=["SAT", "Algebra"])
PILOT = sorted(random.Random("E025 pilot").sample(sorted(KIN), 3))  # every choice was made on these. The scored run uses only the others.
OF = {f: k for k, v in KIN.items() for f in v}


def plays(steps):
    """[15, 15, 15] of True where that three-move script proves the theorem. Each move is tried on every open goal. A move that fails is skipped, and moves left over are ignored. Plain Lean would stop with an error."""
    o = {}
    for s in steps.split():
        m = re.fullmatch(r"([a-o]+)([012])(/?)(\d+)", s)
        if not m: return None
        o[m[1]] = "won" if m[2] == "2" else "on" if m[2] == "1" else "dead" if m[3] else "skip"  # dead: closed the goal, but only by using the theorem itself
    Z = np.zeros((K,) * 3, bool)
    def go(state, left, at):
        for i, a in enumerate("abcdefghijklmno"):
            r = o.get(state + a, "skip"); here = at + (i,)
            if r == "won": Z[here] = True
            elif r != "dead" and left > 1: go(state + a if r == "on" else state, left - 1, here)
    go("", 3, ()); return Z


def load(table=HERE / "table"):
    """{family: [(theorem, scripts that prove it)]} for theorems that at least one script proves, and {family: [tried, provable, failed]}."""
    text = lambda f: gzip.open(f, "rt") if str(f).endswith(".gz") else open(f)
    fam = {r.split("\t")[2]: r.rstrip("\n").split("\t")[3] for r in text(f"{table}/picked.tsv.gz")}; out = {}; n = {}
    for f in sorted(glob.glob(f"{table}/*.tsv*")):
        for row in text(f):
            p = row.rstrip("\n").split("\t")
            if len(p) != 3 or MACHINE_MADE.search(p[0]): continue
            Z = plays(p[2]); c = n.setdefault(fam[p[0]], [0, 0, 0]); c[0] += 1
            if Z is None: c[2] += 1
            elif Z.any(): out.setdefault(fam[p[0]], []).append((p[0], Z)); c[1] += 1
    return {f: sorted(v, key=lambda x: x[0]) for f, v in out.items()}, n


def families(W, pilot, least=24): return [f for k in KIN for f in KIN[k] if (k in PILOT) == pilot and len(W.get(f, [])) >= least]


def compiled():
    so, src = Path(os.environ.get("E025_BUILD", HERE)) / "loop.so", HERE / "loop.c"
    if not so.exists() or so.stat().st_mtime < src.stat().st_mtime: subprocess.run(["gcc", "-O3", "-ffp-contract=off", "-fopenmp", "-shared", "-fPIC", "-o", str(so), str(src), "-lm"], check=True)
    return ctypes.CDLL(str(so))


C = compiled(); ptr = lambda a: a.ctypes.data_as(ctypes.c_void_p); f32 = ctypes.c_float
def seeds(*key, n): return np.random.default_rng([int(k) for k in key]).integers(1 << 63, size=n, dtype=np.uint64)
def untrained(L): return np.zeros((L, D), np.float32)
def improver(L, bold): h = np.zeros((L, E), np.float32); h[:, 0] = np.log(bold); return h
def changed(h, seed, step): k = np.zeros_like(h); C.change_improvers(len(h), f32(step[0]), f32(step[1]), ptr(seed), ptr(h), ptr(k)); return k


class Lab:
    """Every test is n theorems, `tries` guesses each. Each family is split in two by theorem name: solvers practise on one half and are examined on the other."""
    def __init__(s, W, names, n=20, tries=4):
        s.names = list(names); s.n, s.tries = n, tries; Z = []; first = []; half = []; size = []; at = 0
        for f in s.names:
            rows = sorted(W[f], key=lambda x: hashlib.sha256(("E025 split " + x[0]).encode()).hexdigest()); first.append(at); half.append(len(rows) // 2); size.append(len(rows)); at += len(rows); Z += [z.reshape(-1) for _, z in rows]
        # An exam theorem has a twin if exactly the same scripts prove some practice theorem of its family. `new` marks those without one.
        s.new = np.array([i >= a + h and not any((Z[i] == Z[j]).all() for j in range(a, a + h)) for a, h, n in zip(first, half, size) for i in range(a, a + n)])
        s.Z = np.array(Z, np.uint8); s.first = np.array(first, np.int64); s.half = np.array(half, np.int32); s.size = np.array(size, np.int32); s.real = s.Z.astype(np.float32)

    def head(s): return ptr(s.Z), ptr(s.first), ptr(s.half), s.n, s.tries
    def grow(s, fam, seed, x, h, start, to): C.grow(*s.head(), len(fam), start, to, ptr(fam), ptr(seed), ptr(x), ptr(h)); return x
    def test(s, fam, seed, x, tests): w = np.zeros(len(fam), np.int32); C.test(*s.head(), len(fam), tests, ptr(fam), ptr(seed), ptr(x), ptr(w)); return w

    def lives(s, lists, seed, h, count, length, P, step):
        """lists[line] is the families that line may live on. Shorter lists are repeated so every family has equal odds."""
        n = int(np.lcm.reduce([len(a) for a in lists])); q = np.array([np.tile(a, n // len(a)) for a in lists], np.int32)
        C.lives(*s.head(), len(lists), P, count, length, f32(step[0]), f32(step[1]), n, ptr(q), ptr(seed), ptr(h)); return h

    def exam(s, fam, x, part="exam"):
        """The exact chance of proving each theorem in the exam half, averaged. Nothing is sampled. part: exam, new (exam theorems without a twin) or practice."""
        w = x.reshape(-1, 3, K); w = np.exp(w - w.max(-1, keepdims=True)); w /= w.sum(-1, keepdims=True); out = np.full(len(x), np.nan)
        for f in np.unique(fam):
            i = np.flatnonzero(fam == f); at = np.arange(s.size[f]); at = s.first[f] + at[at < s.half[f] if part == "practice" else at >= s.half[f]]; at = at[s.new[at]] if part == "new" else at; Z = s.real[at]
            for j in range(0, len(i) if len(at) else 0, 256):
                q = w[i[j:j + 256]]; J = (q[:, 0, :, None] * q[:, 1, None, :]).reshape(len(q), -1, 1); J = (J * q[:, 2, None, :]).reshape(len(q), -1); out[i[j:j + 256]] = (1 - (1 - np.clip(J @ Z.T, 0, 1)) ** s.tries).mean(1)
        return out


if __name__ == "__main__":
    W, n = load(); print("tuned on", PILOT, families(W, True)); print("scored on", families(W, False)); print("family        tried  provable  failed  flat guess  best single script")
    for f in sorted(n):
        Z = np.array([z for _, z in W.get(f, [])]).reshape(-1, K ** 3).astype(float); best = np.unravel_index(Z.mean(0).argmax(), (K,) * 3) if len(Z) else ()
        print(f"{f:12s} {n[f][0]:6d} {n[f][1]:9d} {n[f][2]:7d} " + (f"{(1 - (1 - Z.mean(1)) ** 4).mean():11.2f}  {Z.mean(0).max():.2f} {', '.join(MOVES[i] for i in best)}" if len(Z) else ""))
