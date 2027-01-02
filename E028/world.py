"""The world of E028: real theorems from Lean's library (the table of E025), and the compiled loop. Used by every script here."""
import ctypes, gzip, hashlib, os, random, re, subprocess, sys
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent; TABLE = HERE.parent / "E025" / "table"
K, NS, MC, MA, OPS = 15, 241, 52, 16, 9
OPNAMES = "blind success failure one all forget recondition reaction opposite".split()
KIN = dict(sequences=["List", "Array", "Vector", "AssocLists"], maps=["HashMaps", "ExtHashMaps", "TreeMaps", "ExtTreeMaps"], machine=["UInt", "SInt", "BitVec", "Fin"], numbers=["Nat", "Int", "Rat"],
           logic=["Logic", "Order"], small=["Option", "SmallTypes"], programs=["Monads", "Iterators", "Range"], solvers=["SAT", "Algebra"])  # as in E025
PILOT = sorted(random.Random("E025 pilot").sample(sorted(KIN), 3)); OF = {f: k for k, v in KIN.items() for f in v}
MACHINE_MADE = re.compile(r"(^|\.)(brecOn|recOn|casesOn|below|ndrec|rec|to[A-Z][A-Za-z]*)$")


def tree(steps):
    """[241 states, 15 moves] of 0 nothing, 1 moved on, 2 proved, 3 no use (closed the goal only by using the theorem itself). None if the line can't be read."""
    o = {}
    for s in steps.split():
        m = re.fullmatch(r"([a-o]+)([012])(/?)(\d+)", s)
        if not m: return None
        o[m[1]] = 2 if m[2] == "2" else 1 if m[2] == "1" else 3 if m[3] else 0
    T = np.zeros((NS, K), np.uint8); L = "abcdefghijklmno"
    for i, a in enumerate(L):
        T[0, i] = o.get(a, 0)
        if T[0, i] != 1: continue
        for j, b in enumerate(L):
            T[1 + i, j] = o.get(a + b, 0)
            if T[1 + i, j] == 1: T[1 + K + i * K + j] = [o.get(a + b + c, 0) for c in L]
    return T


def load(pilot, least=24):
    """Families of the pilot or the scored kin groups, as in E025: provable theorems only, split in two halves by a hash of the name."""
    fam = {r.split("\t")[2]: r.rstrip("\n").split("\t")[3] for r in gzip.open(TABLE / "picked.tsv.gz", "rt")}; got = {}
    for name in ("provable", "rest"):
        for row in gzip.open(TABLE / f"{name}.tsv.gz", "rt"):
            p = row.rstrip("\n").split("\t"); f = fam.get(p[0])
            if len(p) != 3 or MACHINE_MADE.search(p[0]) or (OF[f] in PILOT) != pilot: continue
            T = tree(p[2])
            if T is not None and provable(T): got.setdefault(f, []).append((hashlib.sha256(("E025 split " + p[0]).encode()).hexdigest(), p[0], T))
    return {f: sorted(got[f]) for k in KIN for f in KIN[k] if len(got.get(f, [])) >= least}


def provable(T): return bool((T == 2).any())  # every state in the table can be reached


OBJ = np.dtype([("w", np.float32, (MC, MA)), ("on", np.uint8, (MC, MA))])
def compiled():
    so = Path(os.environ.get("E028_BUILD", "/tmp")) / "e028loop.so"; src = HERE / "loop.c"
    if not so.exists() or so.stat().st_mtime < src.stat().st_mtime: subprocess.run(["gcc", "-O3", "-march=x86-64-v3", "-ffp-contract=off", "-fopenmp", "-shared", "-fPIC", "-o", str(so), str(src), "-lm"], check=True)
    c = ctypes.CDLL(str(so)); assert c.obj_size() == OBJ.itemsize; return c


C = compiled(); ptr = lambda a: a.ctypes.data_as(ctypes.c_void_p)
def seeds(*key, n): return np.random.default_rng([int(k) for k in key]).integers(1 << 63, size=n, dtype=np.uint64)
def blank(L): return np.zeros(L, OBJ)


class Lab:
    def __init__(s, pilot):
        rows = load(pilot); s.names = list(rows); s.kin = [OF[f] for f in s.names]; s.groups = [k for k in KIN if k in s.kin]
        s.size = np.array([len(rows[f]) for f in s.names], np.int32); s.half = s.size // 2; s.half = s.half.astype(np.int32); s.first = np.r_[0, np.cumsum(s.size)[:-1]].astype(np.int64)
        s.T = np.ascontiguousarray(np.array([t for f in s.names for _, _, t in rows[f]], np.uint8))
    def head(s): return ptr(s.T), ptr(s.first), ptr(s.size), ptr(s.half)
    def grow_solvers(s, fam, seed, edits, n, M, x):
        w = np.zeros(len(fam), np.uint64); C.grow_solvers(*s.head(), len(fam), ptr(fam), ptr(seed), edits, n, ptr(M), ptr(x), ptr(w)); return x, w
    def grow_methods(s, fams, seed, edits, judge, M, y, coin=0, names=None):
        names = np.tile(np.arange(OPS), (len(fams), 1)) if names is None else names; names = np.ascontiguousarray(names, np.int32)
        w = np.zeros(len(fams), np.uint64); j = np.array(judge, np.int32); C.grow_methods(*s.head(), len(fams), fams.shape[1], ptr(fams), ptr(seed), edits, ptr(j), coin, ptr(names), ptr(M), ptr(y), ptr(w)); return y, w
    def exam(s, fam, seed, n, x, part=1): w = np.zeros(len(fam), np.int32); C.exam(*s.head(), len(fam), ptr(fam), part, ptr(seed), n, ptr(x), ptr(w)); return w / n
    def home(s, g): return [i for i, k in enumerate(s.kin) if k == g]
    def away(s, g, nf=12):
        """Families of the other kin groups, repeated so that each has the same chance."""
        a = [i for i, k in enumerate(s.kin) if k != g]; return np.array((a * nf)[:len(a) * 1], np.int32)
