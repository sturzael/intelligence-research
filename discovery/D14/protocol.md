# Can a learner infer the extra measurement?

D13 supplied a counter chosen with knowledge of the puzzle. Give a
learner only token strings and equivalence observations on two sizes.
It must keep pairs together when they still agree and split pairs that
break on the second size. The prior-work scope is [D13](../D13/protocol.md)
plus the abstract of [DreamCoder](https://arxiv.org/abs/2006.08381).
That work learns program libraries. Here the search space contains
small additive counters only. We designed it around the D13 conjecture.
No novelty claim.

For each d in 3..5 train on all distinct unordered program pairs that
agree on size d. The label is whether they still agree on 2d+2. Search
integer coefficients in [-2,2] per token, including all zero. Minimise
total wrong pairs pooled across d, then L1 norm, then lexical order.
Freeze before evaluating d in 6..8. A counter predicts continued equality
iff both totals match. Report all minimisers before tie-breaking. Compare
empty, length, swap count, and number of left moves. Require zero false
merges AND zero false splits on every evaluation set, a strict error
reduction over each simple control overall, and recovery of signed shift
up to sign and scale. Count every attempted counter.

Repeat the identical design on a second alphabet with a fourth token
for left twice. Charge primitive length two for that token in the bound d.
The solver is told word boundaries and shown oracle outputs. It is never
given a formula for the counter. It relearns coefficients in this second
alphabet. This tests a larger grammar, not an independent world.
Deterministic grids. US$0. Stop after these two fits and held-out sweeps.
