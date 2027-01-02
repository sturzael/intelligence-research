#!/usr/bin/env python3
"""Choose up to 200 theorems from each family of Lean's own library, with a fixed seed.  python3 pick.py all.tsv picked.tsv"""
import collections, random, sys
GROUPS = {"Nat": ["Init.Data.Nat"], "Int": ["Init.Data.Int"], "List": ["Init.Data.List"], "Array": ["Init.Data.Array"], "Vector": ["Init.Data.Vector"], "Option": ["Init.Data.Option"], "BitVec": ["Init.Data.BitVec"], "Fin": ["Init.Data.Fin"], "UInt": ["Init.Data.UInt"], "SInt": ["Init.Data.SInt"],
  "Logic": ["Init.Data.Bool", "Init.PropLemmas", "Init.Core", "Init.SimpLemmas", "Init.Classical"], "Order": ["Init.Data.Ord", "Init.Data.Order", "Init.Internal.Order"], "Range": ["Init.Data.Range"], "Iterators": ["Init.Data.Iterators", "Std.Data.Iterators"], "Rat": ["Init.Data.Rat", "Init.Data.Dyadic"],
  "Monads": ["Init.Control", "Std.Do"], "SmallTypes": ["Init.Data.Sum", "Init.Data.Prod", "Init.Data.Char", "Init.Data.String", "Init.Data.Subtype", "Init.Data.Function"], "HashMaps": ["Std.Data.DHashMap", "Std.Data.HashMap", "Std.Data.HashSet"], "ExtHashMaps": ["Std.Data.ExtDHashMap", "Std.Data.ExtHashMap", "Std.Data.ExtHashSet"],
  "TreeMaps": ["Std.Data.DTreeMap", "Std.Data.TreeMap", "Std.Data.TreeSet"], "ExtTreeMaps": ["Std.Data.ExtDTreeMap", "Std.Data.ExtTreeMap", "Std.Data.ExtTreeSet"], "AssocLists": ["Std.Data.Internal"], "SAT": ["Std.Sat", "Std.Tactic.BVDecide"], "Algebra": ["Init.Grind", "Init.GrindInstances"]}
by = collections.defaultdict(list)
for line in open(sys.argv[1]):
    k, m, n, prop, depth = line.rstrip("\n").split("\t")
    f = next((g for g, ps in GROUPS.items() if any(m == p or m.startswith(p + ".") for p in ps)), None)
    if f and prop == "true": by[f].append((int(k), m, n, f))
out = [x for f in sorted(by) for x in random.Random(f"E025 {f}").sample(by[f], min(200, len(by[f])))]
open(sys.argv[2], "w").writelines(f"{k}\t{m}\t{n}\t{f}\n" for k, m, n, f in sorted(out)); print({f: (len(by[f]), sum(x[3] == f for x in out)) for f in sorted(by)}, len(out))
