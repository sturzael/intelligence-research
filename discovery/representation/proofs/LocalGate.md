# How many larger rings must we try?

**A result derived after R05 · 2 January 2027.** On 16 tiles we allowed ten moves. The label generator ran each program at all twelve sizes from 17 to 28. Checking **28 alone** gives the same answer about every larger size. Checking **18 and 19 together** also works, even if we never try 17. With access to the program, we can skip the larger rings entirely.

## Statement

Fix g ≥ 1. Use distinct labels, unit turns L and R, and **one fixed local move** X. Specify X by any finite list of transpositions within positions 0 through g. Perform those swaps in order. The entire list counts as one instruction. Keep it unchanged across programs and ring sizes. Each program has at most g+2 instructions.

The following tests are equivalent. None requires observing the ring of size 2g.

| Test | What must agree | Lean theorem |
|---|---|---|
| All future sizes | Final orders for every m > 2g | Definition of the question |
| One larger ring | Final order at any one chosen size n ≥ 3g+4 | `LocalGate.one_size` |
| Two smaller rings | Final orders at both 2g+2 and 2g+3 | `LocalGate.two_sizes` |
| Direct computation | Net signed rotation and the finite permutation on the integer line | `LocalGate.line_iff` |

The [formal statements](LocalGate.lean) concern equality of the position of every label. `index_semantics` proves agreement with the ordinary instruction-by-instruction updates. If the actual length cap is d ≤ g+2, the one-ring bound is n ≥ 2d+g with n > 2g. Neither test size is claimed minimal.

The [Python version](../local_gate.py) computes the last row. The two keys must be produced under the same rules. Fixed points are omitted. A final comparison at 2g is still required if the question includes 2g. The small tag bounds in [R05](../experiments/R05/) instead assume this initial match and constrain how many different tags may be returned. The line method can return a growing list of positions.

## Why an untested smaller size is covered

Write a for the net number of left turns and take d=g+2 for this argument. Keep an integer cursor and replace every X by its list of swaps translated by the cursor. This gives a finite permutation of integer addresses. The final output subtracts a from each resulting position.

1. **A single program touches a short interval.** If it uses X once, the endpoints span at most g. If it uses X at least twice, it has at most d−2 turns, so the endpoints span at most d+g−2. With d=g+2 every individual set of endpoints therefore fits injectively on any ring of size at least 2g+1.
2. **Equal displacements align two programs.** For a program with displacement a, every touched address y satisfies a−d+1 ≤ 2y ≤ a+d−1+2g. When displacements agree, both sets fit into one such interval. At size d+g or larger, distinct addresses in this interval remain distinct. Equal outputs then imply equal permutations on the entire integer line.
3. **Project back separately.** The common permutation moves the same points for both programs. Each moved point projects correctly under either program by step 1. Any residue with no moved point above it stays fixed before subtracting the displacement. The union of the two sets of touched addresses need not fit. This is why the argument also works at 2g+1.
4. **Recover the displacement.** For the single large test, the label at −d lies outside both sets of touched residues. Its output gives the displacement without ambiguity. The two smaller tests need a separate argument.

For the latter argument suppose p has a strictly greater displacement than q. Choose a marker at or just beyond the right endpoint of q's interval in step 2, rounding up. If the endpoint is occupied, advance one more position. The span bound ensures q leaves this marker untouched on both rings. For p, the marker and its touched addresses still fit together on each ring. On the line p must send the marker strictly to the left of q's output, by less than twice the smaller ring size n. This positive difference cannot be a multiple of both n and n+1. The tests would disagree. Interchanging p and q proves equality of the displacements.

## A failure if the move cap is dropped

For g ≥ 2 let X swap 0 and g. Let T be g+1 left turns, one X and g+1 right turns. Compare XT and TX. Both have length 2g+4 and zero displacement.

On the line the two exchanges touch {0,g} and {g+1,2g+1}. The sets are disjoint, so the order of the swaps makes no difference. They remain disjoint on the ring of size 2g and every ring from 2g+2 onwards. **Only at 2g+1** does the second pair wrap to {g+1,0}. The shared position makes order matter. [Boundary.missed_size](Boundary.lean) verifies the whole family. This is an obstruction to removing the length condition. The first failing length remains open here.

## How this changes the experiment

The full-range generator remains a useful independent reference. On the [held-out R05 challenge](../experiments/R05/raw.jsonl), it used 1,486,050 future program simulations. Applying the one-size theorem to the same 127,938 words would require 127,938 simulations and 1,166,220 instruction visits. Direct comparison on the line also reads each word once and must process its swaps, store the changed addresses and compare the records. These are operation counts. We did not measure either new baseline in the original timing run.

The [replay](../experiments/R05/check.py) checks partitions in both directions over all 176,898 word entries in the twelve original cases, including words with different starting orders. It compares the complete future trace against the last order alone, the two smaller orders and the line key. The cases overlap. This checks the Python implementation on the frozen swap data. The Lean statements cover the specified class of gates. `cycle_step` and `cycle_fits` verify the orientation and applicability of the three-cycle proposed for R06. No R06 learner has been scored.

## Prior work and remaining uncertainty

The decomposition into a translation and a permutation of finite support has clear precedents. These are selected passages read for this comparison.

- Corentin Bodart, [Rational cross-sections, bounded generation, and orders on groups](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.12920), opening of §6.1 through Definition 6.2. The line action lives in Houghton's group H₂. The paper studies a different question about representatives of elements. A particular gate may generate a proper subgroup.
- Henry Bradford, [Controlling LEF growth in some group extensions](https://link.springer.com/article/10.1007/s10801-026-01502-1), Lemma 3.10 and Proposition 3.11, including the first steps of the latter proof. The group action and conjugated finite permutations are separated and retained in a local embedding. The ring test observes only the combined final order, so it needs the displacement recovery argument.
- Ville Salo, [Universal gates with wires in a row](https://link.springer.com/article/10.1007/s10801-021-01053-7), Lemma 5 and the first part of its proof. A common window gives a sufficient condition for composing shifts and local reversible maps on binary strings on a cycle. Here each program's footprint can be projected separately after equality on the line has been established.

I did not find the exact finite-size tests in those passages. This is a limited comparison. Priority remains unresolved. See also the [earlier review](../review.md).
