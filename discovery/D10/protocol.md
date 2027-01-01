# Can learning two words make a solver faster?

[DreamCoder](https://arxiv.org/abs/2006.08381) learns reusable program
libraries. Read the abstract only. We isolate a tiny case where every
two-word library can be compared. No claim about human language, hidden
reasoning, model tokens or novelty.

Start with an ordered list of n distinct tiles. The solver can rotate left
(L), rotate right (R) and swap the first two (S). Breadth-first search
retains the first program per state. Add two distinct two-step words,
excluding identities LR, RL, SS. Always try primitives first, then words
in lexical order. Renaming alone cannot affect this search.

Learn on n=5. Compare the two most frequent adjacent pairs in shortest
primitive solutions with the library minimising summed first-discovery
cost across all targets, breaking ties lexically. Freeze both before
testing sizes 6 and 7. Include all 15 libraries and the primitive baseline.
Charge each attempted primitive, even on duplicate states. Report training
expansions separately. Secondary measure: mean shortest word count.
Require lower mean primitive cost than baseline and median library at
both test sizes. A shorter program alone is insufficient. Include compiled
unit-cost counts as a sensitivity check. Stop after the grid. No RNG.
