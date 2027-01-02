# How the eight counterexamples were found

This is a retrospective record of the proof search after [R05](../).
Both original scripts were recovered from the working directory. The text
files capture a fresh replay on 2 January 2027. The scripts read only the
training cases through [samples.py](../samples.py). Neither selects a
learner or uses the held-out scores. Digits 0, 1 and 2 mean L, R and X.

1. [Finite search](reduce05.py) · [Replay](reduce05.txt). We first tried
   729 register descriptions with zero initial value and multipliers and
   offsets in {−1,0,1}. Each example covers the pairs of registers that
   both give identical readings to two words that must be separated.
   Greedy selection covered all ordered pairs in ten examples. The
   diagnostic subsets labelled 3 and 5 left gaps. These subsets filter
   by the gap of the first retained representative of each collision
   pattern, so those gaps in coverage do not prove a solution exists.
2. [Symbolic search](symbol05.py) · [Replay](symbol05.txt). At gap four
   we instead tracked the coefficients of the initial value and the
   three offsets. Each of the 27 multiplier triples gives one symbolic
   expression per word. Covering all 378 unordered pairs of triples
   including repeats took nine examples greedily. A bounded search
   using 29 maximal collision patterns found eight.
3. [Lean certificate](../../../proofs/AffineLimit.lean). The eight
   pairs appear in the same order in `AffineLimit.pairs`, with S for X.
   Lean independently checks all 729 ordered pairs of multiplier triples,
   equality on eight tiles and disagreement on nine. This rules out
   every two-register readout in the stated class for arbitrary integer
   offsets and initial values. The proof needs only sufficiency of eight.

Reproduce the archived searches from the repository root using Python 3.12.
The comparisons read the saved files without replacing them.

```sh
cd discovery/representation/experiments/R05
PYTHONPATH=. python3 -B derivation/reduce05.py | diff -u derivation/reduce05.txt -
PYTHONPATH=. python3 -B derivation/symbol05.py | diff -u derivation/symbol05.txt -
```
