# R03 · Do the old counters already know enough?

**Design before scoring · 2 January 2027 · Local CPU · US$0**

R02 discarded information by keeping only signs. Can two bits chosen from the same registers, with access to the task size, keep exactly the matches that persist on every larger ring? We know an analytic solution using exchange sites. This is a reconstruction test with a known target. Neither the site list, the analytic tags nor the Lean proof is an input to fitting.

## Design and exposure

The starting ring has 2g distinct labels. L and R rotate one position. X exchanges positions 0 and g, and g stays fixed as the ring grows. Enumerate every word through g+1 moves, including the empty word. One example is an unordered pair of distinct words that produces the same starting order. A positive example agrees at every subsequent size through 2(g+1)+g inclusive. [The horizon proof](../../proofs/Horizon.lean) makes this equivalent to agreeing at every larger size.

Fit on g = 3, 4, 5 together. Freeze the entire candidate set and selection before evaluating g = 6, 7, 8, 9, 10. Gaps 6 and 7 have prior R02 results. Gaps 8 through 10 extend that grid. Smaller words and some future ring sizes recur. The held-out unit is a gap and its task, not an individual word or ring size. Report separately the pairs involving at least one word longer than any in training. Deterministic, no seed.

Use R02's integer registers a and b, initially zero. L adds one to a and subtracts one from b. R does the reverse. X negates b and leaves a unchanged. The learner receives distinct (a,b,g) rows and constraints on whether two rows must have equal or unequal tags. Duplicates do not weight this exact fit. We supply g. It is also half the starting size and one less than the move limit. This design cannot distinguish those three sources of information.

We already suspect that removing g creates incompatible labels. In the g=4 task, LLXRR and RRXLL must separate. In the g=5 task, XLLXRR and LLXRRX should agree. The two pairs present the same unordered pair of register readings. This prior reasoning influenced the split and is not a discovery credit for the learner.

## Search contract

One bit is a comparison or a binary AND/OR tree of up to three comparisons. Compare either register with 0, g, −g, the other register, its negative, 1 or −1. Operator order is less than, greater than, equal, unequal, at most, at least. The left register order is a then b. Combine two bits with at most four comparisons in total. No arithmetic beyond the listed inputs. No direct tests on tokens, labels, positions, length, swap count or witnesses.

Enumerate bottom up. At each size collapse expressions giving the same truth vector over all training readings, retaining the first in generation order and preferring smaller trees. Generate pairs of subtrees smaller first, then by retained generation order, avoiding symmetric repeats. Try AND before OR. For output bits, identify complements and drop constants and any bit that separates a positive pair. Search unordered bit pairs in increasing total comparison count, then by retained generation order. Require every negative pair to be separated. Retain all minimal training-distinct representative pairs at that cost. The first is the primary result. Record the number of evaluated candidates, representatives and ties. Training-equivalent discarded syntax can behave differently later. Do not choose a different winner after evaluation.

Controls are the original R02 signs, the full pair of integers, the sign of a alone, and a alone. Also try the same synthesis without g, and without b (drop unavailable operands). If the projected data itself conflicts, record a witness and stop that arm before searching. These controls test information sufficiency. They are not matched for runtime. No incumbent gets the answer key. Only after freezing may the analytic theorem be used as an independent check.

## Decision, budget and stopping

Require the primary tag to make zero false merges and zero false splits on every held-out task. Any failure defeats empirical success. Report every tied representative's transfer outcome, including failures, and compare to the two ablations. The four-value bound at these gaps is known. An all-gap result additionally requires a Lean proof for the frozen primary formula, allowing bit permutations and complements only. Do not equate a grid pass with a proof. If fit fails, retain the failed fit and report controls.

Run the fixed grids once, followed by deterministic verification. Stop at g=10. CPU only, no paid calls, no scheduling. Report data generation, fitting and test volumes separately. Record any change to this plan beside the original. Programmers supplied the grammar, features, search and challenge. This tests whether a short readout can be selected from examples, not open-ended language invention.

## Context

[R02](../R02/) fixed the counters and used the three signs. [Alur et al., Syntax-Guided Synthesis](https://www.microsoft.com/en-us/research/wp-content/uploads/2013/05/fmcad13.pdf) formalise synthesis constrained by a grammar. [Jha et al., Oracle-Guided Component-Based Program Synthesis](https://people.eecs.berkeley.edu/~sseshia/pubdir/synth-icse10.pdf) use examples and components. I checked the abstracts and introductory passages only. This pilot fits pair constraints rather than labelled outputs. It makes no priority claim.
