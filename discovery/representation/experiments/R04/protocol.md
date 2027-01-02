# R04 · Can the learner choose both the counters and the questions?

**2 January 2027 · US$0 · local CPU only · pre-scoring protocol**

R03 selected two questions about two supplied counters. We know that an exact solution exists. Here the search gets anonymous word strings, the integer gap g and labels on pairs. It must also select the update for every letter in each counter. This tests recovery under a supplied grammar. Neither open-ended invention nor a claim of priority follows.

## What the learner sees

Use the [R03 task](../R03/protocol.md) unaltered. On 2g distinct tiles, each word has at most g+1 moves. X exchanges positions 0 and g, with g fixed on every larger ring. L and R rotate by a unit. For each gap, enumerate all words including the empty one. Give labels only on distinct words with identical starting outputs. Keep together if still equal at all sizes from 2g+1 through 3g+2 inclusive. [Offset.finite_iff](../../proofs/Horizon.lean) justifies this test.

Train on g=3,4,5 together. Apply each of the six permutations mapping L,R,X to 0,1,2. Sort the renamed pairs by their contents so input order cannot disclose the map. Use separate processes in a fresh directory containing the learner and the generic R03 expression search. Do not send the map, simulator, test examples, analytic formula, register values or earlier fits to the blind runs. This is input isolation, not a claim of security or investigator blindness.

Give g=2 as a **separate negative control**. From unequal labels find a clique of six mutually incompatible words within a single starting output. Exhibit the words or record failure. Four output values cannot distinguish six behaviours. Keep these pairs out of training.

## Space, ordering and budget

Each of two integers starts at zero. Each letter independently selects x ← m x + c with m,c in {-1,0,1}. There are 729 descriptions per register. An always-zero register gets the identity representative. For others fix the first nonzero increment in anonymous letter order to +1 by reflection of the register. Both signs are expressible by the R03 comparisons. Test unordered pairs including repeats. This leaves 352 representatives and 62,128 pairs. Do not require a solution to reproduce any specific previous coefficients.

Order by the sum of violations of observed length-two identities (positive pairs with the empty word). Count one per distinct identity and register where the update fails to return 0 or 1 to itself. These two probes determine an affine map. Next prefer fewer changed coefficients relative to x ← x. Break ties by the register indices after sorting registers by individual violations, number of changes, then coefficient tuples. This biases the search towards reversibility without requiring it. No candidate is excluded by that preference.

Reject a pair if a required separation has identical readings. Then identify equal readings at the same g and take the transitive closure of all required equalities. Reject if a separation is internal to a resulting component. This is necessary for **any** deterministic readout, even with unlimited output values. Also reject pairs requiring more than four colours if a certificate is available. Passing consistency alone is not evidence of a two-bit solution.

For surviving updates use [the R03 bit grammar and deterministic first fit](../R03/synthesis.py) on the training readings. Include all words in the truth vectors. Stop at the first register pair with an exact formula and freeze its first minimum-cost representative. Report ties at that pair. At most 62,128 pair visits and eight full expression searches per blind run. Stop earlier on success. A separate exhaustive count of the two consistency filters on the same 62,128 pairs, once in the identity naming, measures how much choice was left before the formula search. Report this diagnostic separately and never feed it back into selection.

## Controls, cost and exposure

- Run the same procedure and caps in pseudorandom pair order once per naming. Shuffle the ordered pairs with Python 3.12 Random(20270102 + i), where i is the zero-based lexical permutation index. These are six sensitivity checks, not independent trials. Report attempts, shortest successful pair position, searches, elapsed time and peak process RSS. Compare search effort without claiming a general speedup.
- Restrict both registers to additions (m=1). Check all 105 normalised pairs unless an exact fit is found. The same histogram on an unequal pair certifies failure of any additive system.
- Give the inherited registers in the correct orientation to the fixed control alone. Refit only the output questions. These privileged inputs are an upper bound on accuracy. Count fixed-control work separately.
- Charge label generation once per task and report how many simulations and primitive applications it took. Record timing separately from reproducible counts. No paid services, training model calls, RNG beyond the six declared seeds or scheduled runs.

## Decisions and stopping

Publish the protocol before scoring. Freeze learner code, outputs, and winners before any transfer test. Test every selected candidate on g=6–10 (regressions) and g=11 (fresh, 22 tiles, 12 moves). Use all pair multiplicities, count false merges and false splits separately, and report the subset involving a word longer than six. Compare with the fixed control. Repeated words and renamings are dependent. Score fits against simulated future orders. Check the totals independently against the analytic theorem after freezing.

Success means all six guided fits make zero errors in both directions on every test and the four-tile impossibility witness is recovered. Any failure stays in the record. Generality across g ≥ 3 additionally requires a Lean proof for the selected updates and formulas after decoding the six maps. Lean does not certify Python. If selection fails, keep the first results intact and propose a separate experiment on choosing a distinguishing label. One scoring pass and deterministic verification. Stop after this grid, the diagnostic, timing, verification and proof attempts.

## Relevant precedent

[Alur et al., Syntax-Guided Synthesis](https://www.microsoft.com/en-us/research/wp-content/uploads/2013/05/fmcad13.pdf) study synthesis under a grammar. [Aarts et al., Learning Register Automata with Fresh Value Generation](https://paulfiterau.github.io/publications/2015-ICTAC.pdf) use active model learning and abstraction refinement for data-carrying actions. I checked the abstracts and introductory passages only. Here the alphabet is finite, the registers are small affine recurrences, and supervision is equivalence within an observed output. The comparison with [R03](../R03/) isolates removal of the register definitions.
