# What Lean checks

Use [the verifier](../verify.py) from the repository root. It compiles the original [Cutoff.lean](../../Cutoff.lean) first. S in the shared syntax means X here. Labels are distinct. Each word has its own length bound d. The gap g stays fixed when the ring grows.

## A stronger direct test for local permutations

For programs of length at most g+2, one ring at 3g+4 or the pair at 2g+2 and 2g+3 determines agreement at **all** sizes above 2g. This covers any fixed list of swaps within positions 0 through g as a single move. Reading the program permits [direct comparison on the line](../local_gate.py). See the [argument, cost and counterexample](LocalGate.md), [formal proof](LocalGate.lean) and [length restriction](Boundary.lean). These were derived after the experiments below.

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

## One extra move

[R05](../experiments/R05/) keeps the same swap gap and lets each program use g+2 moves. The next three files establish the **selected** formula for every g ≥ 3.

1. [Residues.lean](Residues.lean) studies what can already be read from the starting order. Let a be the net number of left turns, i an exchange address, and r = 2i−a. When two starting orders and drifts match, each opposite pair has been exchanged with the same parity. This determines the parity of any test periodic in i modulo g. The learned test r > 0 differs from the periodic test 0 < (r mod 2g) < g exactly on the outer sites r ≥ g or r < −g. So the two learned bits agree exactly when the outer parities agree. See `Repair.flag_iff`.
2. [Edge.lean](Edge.lean) handles the lost information. Every site has −g−1 ≤ r ≤ g+1. Reaching an outer site consumes enough turns to leave at most two exchanges. If the outer parity is even, any excursion is a cancelling double. The remaining footprint embeds at the starting size and every larger size. With odd parity the extreme sites either match directly or both opposite endpoints have been visited. Visiting both spends every turn and fixes their order. Conversely, an unmatched outer site moves a tile that a trace in the inner band cannot touch on a sufficiently large ring. This gives `Repair.fixed_drift` in both directions.
3. [Repair.lean](Repair.lean) groups drift into three ranges, a ≤ −2, −1 ≤ a ≤ 1 and a ≥ 2. Matching orders make the drifts congruent modulo g. Two different drifts in the same range would have magnitudes 2 and g+2. The extreme one has no exchanges. The other must visit every residue with only two turns. This forces g=3 and odd learned parity, distinguishing it from the first. In the reverse direction, a sufficiently large matching order already forces equal drift. The combined result is `Repair.exact_tag`.

### Sharp output sizes

These results were derived after selection. The tag is a function of one word. It can use information that is already visible in the starting order.

- [Small.lean](Small.lean) proves the six- and five-word obstructions at g=3 and 4 by checking each pair at sizes 2g and 2g+1. The selected three booleans admit just six combinations. For g=4, the positions of labels 1, 2 and 3 select one of 32 entries. Each entry names a missing code below five. Lean checks this certificate on all 1,093 words of length at most six. Reassigning code five to that absent code preserves equality inside each starting order.
- [Large.lean](Large.lean) proves that g ≥ 5 needs just four codes. Use the sign of a and the learned parity, inverting the latter at a=0. For two distinct drifts of matching sign the long walk can exchange at most twice. The other walk can reach at most three consecutive residues. Covering all g residues forces g=5, with drifts 5 and 0. In that exceptional case the two parities coincide before the inversion, so the inversion separates them. The four old lower-bound words still fit. This proves optimality for every g ≥ 5.

### Why two independent affine registers fail

[AffineLimit.lean](AffineLimit.lean) gives eight pairs at gap four. For each of the 27 slope triples a register ends at a linear expression in its initial value and its three token offsets. `AffineLimit.symbolic` proves the symbolic evaluation correct for arbitrary integers. The kernel checks that every ordered pair of slope triples collides on at least one witness in **both** four-coefficient vectors. That witness matches at eight tiles and separates at nine. No output function of the two readings can restore the missing distinction. The theorem applies to independent updates with slopes −1, 0 or 1.

## A one-pass implementation at the minimum output size

[Online.lean](Online.lean) is a mathematical follow-up. The R05 learner chose a two-pass formula. A different implementation can answer the same equality question in one pass. Its numeric tags need not match the learner's numeric tags.

For g ≥ 5, store signed displacement and the first two exchange addresses. On the third exchange, discard both and mark overflow. A third exchange leaves at most g−1 turns, so all exchanges lie in the inner band. The outer parity must then be zero. Otherwise count the saved addresses satisfying 2i−a ≥ g or 2i−a < −g, modulo two. Invert at zero displacement. Return that bit and the sign of a.

When the two displacements coincide, `Repair.flag_iff` permits replacing the original parity with this outer parity. When they differ but the signs agree, `Large.exceptional` isolates the only possible case, gap five with displacements five and zero. Neither word has an outer site. The inversion resolves this case.

At g=3 or 4, there are at most six moves. Retain the addresses and use the earlier six- or five-value construction. At g=4 the scan also tracks the three positions required by the missing-value table.

- `Online.bounded` checks the number of retained addresses after any prefix.
- `Online.range` checks the upper bound on the numeric tag.
- `Online.exact_tag` proves the one-pass tag exact for every g ≥ 3, at most g+2 moves and equal starting orders.

The address count is bounded. The number of bits required for each signed address and the drift grows with g. [online.py](../online.py) implements both the tag alone and a comparison that also computes the initial orders. Its sparse record of swapped positions is additional memory. The Python checks compare against the original frozen grid. Only the Lean definitions have the formal guarantee.

## A uniform obstruction as word length grows

[MemoryLimit.lean](MemoryLimit.lean) has two different length assumptions. For g=2k, k ≥ 2, consider X L^k X L^k and L^k X L^k X. The exchanges occur at (0,k) and (k,2k). On a ring of 4k tiles, the exchanges at 0 and 2k are the same pair of tiles and commute with the one at k. On 4k+1 tiles, following tile zero distinguishes the programs. Both inherited R04 counters have identical readings between the two words. This proves `MemoryLimit.even_gap` for length g+2.

For g divisible by four, choose k=g/2 and append LX to both words. The common suffix preserves equality and inequality because both moves are bijections. For any independent register of the form x ← m x + c with m in {−1,0,1}, a reset on L or X erases the past during the suffix. Without resets on those letters, the even-length run of L acts as a translation. Applying that translation and X twice in either order gives identical readings. This works coordinate by coordinate with arbitrary integer offsets and starting values. Thus `MemoryLimit.arbitrary_family` rules out **any number** of these independent registers, with any final readout, at length **g+4** for gaps divisible by four. The proof makes no claim about interacting registers. It does not assert that g+4 is the first length where this happens.
