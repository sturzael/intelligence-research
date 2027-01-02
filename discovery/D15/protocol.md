# How small can the message be?

D13 kept a full signed counter. After seeing D13 and D14 we ask if
recording just its sign (negative versus nonnegative) suffices one
tile later, at n = d+1. The target is an exact one-bit threshold, not
a claim about the number of bits used internally to compute that bit.
At n = d, doing nothing and rotating a full turn each way already
give three different future behaviours for one output.

For every d = 3..9 and n = d..2d+1, enumerate all L/R/S programs of
length ≤ d. Compare sign, parity, and no tag. Grouping by the full drift
is the reference per D13. Count false merges and the largest number of
different drifts attached to any output (a lower bound on alphabet size
for a deterministic per-program tag). Record the first failing pair.
Stop after that grid and proof attempts. Any error at or above d+1
defeats sign sufficiency as stated. Report finite evidence separately
from theorems. No RNG. Local CPU only. Same literature scope as D13.
