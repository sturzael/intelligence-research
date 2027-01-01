# Observation · How much work does one bit save?

We built one dictionary on seven tiles after fitting the counter in D14.
The sign test was supplied. [Review and cost comparison](../representation/review.md).
For each program of up to six primitive
moves, keep the order and one flag derived from the frozen D14 weights.
Skip a program when an earlier, shorter or lexicographically preferred
one gives the same pair. This produced **908 substitutions**. Every
entry, including its replacement, matched the table learned using thirteen
tiles with no flag.

We compiled the substitutions into a 94-state filter. It decides which
moves to try next from a suffix of the current path. This avoids scanning
a list of forbidden words for each attempted move. We then visited every
reachable target from the ordered state on seven, eight and nine tiles
and checked each distance against ordinary breadth-first search.

| Method | Search moves | Setup moves | Total moves | Missing | Longer |
|---|---:|---:|---:|---:|---:|
| No filter | 1,224,720 | 0 | 1,224,720 | 0 | 0 |
| Cancel inverse pairs | 816,483 | 0 | 816,483 | 0 | 0 |
| Seven tiles, order only | 698,096 | 1,092 | 699,188 | 1,564 | 168,764 |
| Seven tiles, order and bit | 758,102 | 5,430 | 763,532 | 0 | 0 |
| Thirteen tiles, order only | 758,102 | 1,092 | 759,194 | 0 | 0 |
| Refit on each size | 755,460 | 3,276 | 758,736 | 0 | 0 |

The bit kept all **408,240** shortest distances and cost 6.49% fewer
moves than cancellation under this accounting. Direct larger training
and refitting each cost fewer moves overall. The benefit of the bit
is a smaller sufficient observation and a reusable table. The fastest
looking unguarded filter lost targets.

**Accounting.** Setup includes 1,092 prefix applications per dictionary
and, for the bit, 4,338 primitive applications to obtain D14 training
observations. The one-bit and large-table filters each required 282
compiler transition checks and 408,240 runtime lookups. Cancellation
required 12 and 408,240. Refitting required 801 and 408,240. The move
metric ignores table construction arithmetic, comparison of D14's 125
candidate counters, memory and list copying. It is not elapsed time.
These are exhaustive sweeps from one origin, not 408,240 independent trials.

The math covers the local substitution rule. Every shortest, lexically
first path avoids a subword replaceable by a shorter or lexically earlier
path. The Python implementation is checked by sweeps and separate tests,
not by the Lean proof. See the [protocol](protocol.md), [solver](run.py),
[records](raw.jsonl), [checks](../test_transfer.py) and [proof](../Cutoff.lean).
