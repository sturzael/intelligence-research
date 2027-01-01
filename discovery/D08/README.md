# D08 · Observation: choosing from recent costs did not reliably win

Queries for 192 scored labels per family, pooled over eight rotations.
All selected answers were exact. Lower is better.

| Family | Recent costs | Cache first | Update | Cache | Bits |
|---|---:|---:|---:|---:|---:|
| Linear switch | 232 | 384 | 232 | 384 | 576 |
| Square switch | 376 | 384 | 584 | 384 | 576 |
| Changing blocks | 420 | 768 | 412 | 768 | 576 |
| Drift | 384 | 360 | 672 | 360 | 576 |

Only the square switch beat all controls. With training included the
selector used 328, 472, 516 and 480 queries. It evaluated 808, 7,224,
3,328 and 3,888 affine candidates respectively, including simulated
alternatives. Even the eight-query saving on square could be expensive.
On drift each context returns after eight steps, cancelling the time
term modulo eight. That makes the scored part cacheable after one pass.
This is a limitation of the frozen design. Do not interpret it as
continually changing answers. The 8-step window also matches the period.

Run `python -B discovery/D08/run.py` for totals. Each line gives family,
start index (0 includes training, 8 excludes it), the five table columns
and affine evaluations. Raw trace entries contain context, recovered
label, choice, cache-first choice, affine evaluations, then query counts
for update, cache and bits. Counterfactual replies use only the decoded
answer. The selection step cannot see that answer in advance.
