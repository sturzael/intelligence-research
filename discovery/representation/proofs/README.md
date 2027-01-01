# What Lean checks

Use [the verifier](../verify.py) from the repository root. It compiles the original [Cutoff.lean](../../Cutoff.lean) first. S in the shared syntax means X here. Labels are distinct. Each word has its own length bound d. The gap g stays fixed when the ring grows.

## A finite test for an infinite tail

[Horizon.lean](Horizon.lean) generalises the cursor argument. An exchange at signed cursor address i touches i and i+g. A word of length at most d can only exchange within the interval from 1−d through d−1+g. At size 2d+g or larger, that interval embeds without collisions and the label at −d is untouched. Its final position determines the signed displacement. Equality lifts to the integer line and then projects to any other size at least 2d+g.

- `Offset.index_semantics` identifies the cursor semantics with ordinary index updates.
- `Offset.finite_iff` proves that, starting at n, it suffices to compare **every size** from n+1 through max(n+1, 2d+g). This sufficient horizon has no claim of minimality. Omitting intermediate sizes can miss a failure.

## Why six values are necessary and sufficient on four tiles

[Six.lean](Six.lean) fixes g=2 and d=3. The six [witnesses](../) agree at four and are pairwise different at five. `Six.six_necessary` proves that any safe per-word tag assigns six distinct values. `Six.order_matters` isolates the LLX/XLL failure. `Six.exact_tags` checks both transcribed fits on all 40 words against each other in the kernel and uses the horizon to reach every larger ring. The arithmetic tag has type Bool × Fin 3. This meets the lower bound.

## Why four values suffice for every g ≥ 3

[Opposite.lean](Opposite.lean) is a post hoc proof for the entire family n=2g, d=g+1. It preserves the exact move limit. It does not extrapolate from the five measured gaps.

Let a be the final signed displacement. Record i at every exchange before reducing the cursor modulo the ring. The first bit says a < 0. The second is true if **any** exchange satisfies

```
2i − a = g    or    (a = g and i ≠ 0).
```

The extra clause handles the g=3 case. It is written uniformly for all g ≥ 3. An empty exchange list gives false.

1. **Determine the drift.** Every exchange preserves the physical label position modulo g. Equal outputs therefore give congruent drifts. Two different drifts with the same sign bit would differ by g. One word has absolute drift at least g and can afford at most one exchange. Every residue must be touched across the two words, so the other has at most two rotations. Its second bit is false. Matching that bit confines any exchange of the high-displacement word to residue zero. The other word must then visit both +1 and −1. Its rotation budget and final displacement rule this out. See `no_gap`.
2. **Recover the unwrapped action.** With equal drift, every exchange obeys −g ≤ 2i−a ≤ g. The second bit excludes one endpoint consistently in both words. Their sites span strictly less than g, so even including the other endpoints i+g the touched addresses span strictly less than 2g. Equality on the starting ring lifts. Conversely a marked exchange uses the entire movement budget except one swap. A larger ring reveals its far endpoint, forcing the same mark on a stable match. This proves both directions in `Opposite.exact_tag`.
3. **Prove optimality.** X followed by g left moves, g left moves followed by X, and the two right-moving versions all agree on 2g tiles. They receive four different tags. Exactness separates their future behaviours, so every safe tag must distinguish all four. See `Opposite.four_necessary`.

The proofs concern equality of per-word annotations alongside the observed ordering. They do not lower-bound arbitrary pairwise algorithms, identify the best starting size for every gap or certify Python. The verifier cross-checks the fitted formulas with separately written Python implementations. The general construction was derived after scoring. There is no claim that the learner invented it.
