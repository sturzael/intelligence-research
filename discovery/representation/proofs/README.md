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

## Can the old registers express an optimal tag?

[Readout.lean](Readout.lean) uses the original signed displacement a and the reflected counter b from [Six.lean](Six.lean). The [frozen R03 winner](../experiments/R03/fit.jsonl) keeps a < 0 and the truth of **a = b or both values are below g**. The theorem `Readout.exact_tag` checks the formula as selected, for all g ≥ 3, starting at 2g with at most g+1 moves per word. The swap stays at gap g. The result covers every larger target.

With no exchange b = −a. With a single exchange at i, b = 2i−a. With two or more exchanges both registers have magnitude below g. In most cases the new second bit complements the earlier mark. In the remaining cases it agrees. The proof shows that two programs with the same starting order and first bit always fall on the same side of this distinction. A program on the boundary has large displacement and can exchange only at 0 or g. A different drift would force the other program to reach both +1 and −1 in a walk of at most two rotations with zero drift. With equal drift, a single exchange must hit the same endpoints. Therefore the two tag systems induce the same equality decisions even when their bit values differ.

## Why discarding the size can never work for these registers

[Context.lean](Context.lean) allows an arbitrary context code of g and arbitrary tag output. `Context.distinct_context` states that an exact readout of this code and (a,b) must assign different context codes to any gap 2k with k ≥ 2 and any h > 2k.

At gap 2k use the programs L^k X R^k and R^k X L^k. On the 4k starting tiles they exchange the same two positions, then separate on a larger ring. At gap h use X L^k X R^k and L^k X R^k X. The exchanges are now disjoint and commute. Both pairs feed the readout (0, 2k) and (0, −2k). They require opposite decisions. In particular all even gaps from four upwards need distinct codes.

The impossibility is about **exact** classification given these two registers. It leaves open different registers, extra word features, other tests and conservative rules that split some valid pairs. The comparison at a fixed known gap needs only two output bits.

## What changes when the search chooses the updates too?

[Anonymity.lean](Anonymity.lean) checks the [frozen R04 fits](../experiments/R04/fit.jsonl) after decoding the symbols. In the main orientation a is the signed displacement. The other counter b moves in the same direction as a. An exchange sends b to c−b. The guided fits use c=0 and keep the bits **a < 0** and **a = b or both counters below g**. The alternate random fit uses c=1 and changes the equality test to **b < 0**.

With no exchange, b=a. With one exchange at i, b=c+a−2i. With more exchanges, the parity of their count bounds b below g. In `polarity`, these facts isolate the traces where the new bit equals the old analytic mark. Everywhere else it complements that mark. `preserve` shows this distinction is forced by the starting order and sign. The main steps are as follows.

1. An exceptional trace contains at most one exchange. Different drifts would force the other trace to visit too many residues in at most two turns. A late exchange in the alternate formula needs a separate check of residue two.
2. For equal drifts a single exchange must be matched at the same residue modulo g. The site bounds allow the other trace at most two exchanges. Two transpositions cannot compose to a single transposition. The possible sites differ by zero or ±g and give the same polarity.
3. Interchanging L and R reflects every tile index x to (g−x) mod n. This exchanges the two endpoints of X and works on every larger ring. `exact_decoded` therefore covers both orientations and both choices of c.

The theorem assumes g ≥ 3, at most g+1 moves per program and equal orders on 2g tiles. The fixed control uses [Readout.lean](Readout.lean). The [Python checks](../experiments/R04/check.py) match each selected expression and update table to the corresponding mathematical definition. This link depends on the transcription.

## Why adding ordinary counters cannot rescue the control

In [Anonymity.order_required](Anonymity.lean), a streaming tag consists of any initial state, a fixed update for each token and an arbitrary final readout. The state can be unbounded. For either rotation T, some prefix of j copies of T, with 0 ≤ j < g, must lead to a state on which the updates XT and TX give different results.

Otherwise, by induction, moving the exchange from the beginning to the end of g turns preserves the state. Applying the same readout would give equal tags to two of the four words separated by `Opposite.four_necessary`. The result applies separately to each rotation. The critical prefixes may differ. Additions commute on every state, so this excludes every number of purely additive counters.
