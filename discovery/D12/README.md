# Observation · A perfect slice hid broken coverage

Learn a rule such as “skip LLL if RR does the same thing”. On five tiles
three left rotations equal two right rotations. On seven they differ.
The guard checks each proposed rewrite on the new ordered list.
[Lean](../Language.lean) proves equality then holds under any relabelling
of that list. Python checks coverage separately.

| Seven tiles | Hard / 64 | Broad / 64 | Missing | Longer paths | Sweep moves |
|---|---:|---:|---:|---:|---:|
| No filter | 53 | 64 | 0 | 0 | 15,120 |
| Cancel inverses | 63 | 64 | 0 | 0 | 10,081 |
| Unchecked | 64 | 64 | 1,744 | 2,803 | 3,851 |
| Checked | 63 | 64 | 0 | 0 | 9,272 |

The first two columns use search from both ends. The rest use complete
forward sweeps, including the final frontier. Meeting in the middle can
assemble a path the forward filter would reject. Missing means missed
by this solver, not mathematically impossible. On six tiles unchecked
transfer missed 234 targets and lengthened 250. Checked transfer matched
all 720 distances.

The guard retained 802 of 1,004 rules. Each dictionary costs 1,092 moves
via prefix reuse, once in training and once per deployment size. With
calibration, seven tiles cost 10,364 versus 10,081 for cancellation.
Six cost 2,432 versus 1,441. The strict win failed. Even these counts omit
filter overhead. At seven tiles the checked sweep made 15,120 filter calls.
There is no wall-clock speed claim.

In raw.jsonl, sweep records count calls and list up to three failing
targets. Trial entries contain target, expanded path or null, moves and
filter calls. Training and calibration costs are shared across queries.
