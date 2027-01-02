# D07 · Observation: updating helps after one switch

Queries per 16 scored labels (lower is better). All 480 answers were exact,
including the first eight episodes per stream.

| Stream | Update | Frozen | Cache | Frequency | Bits |
|---|---:|---:|---:|---:|---:|
| Stable | 16 | 16 | 28 | 58 | 48 |
| Switch | 21 | 64 | 34 | 64 | 48 |
| Square | 56 | 64 | 34 | 55 | 48 |
| Alternate | 47 | 40 | 31 | 52 | 48 |

The updating learner used 6, 11, 21 and 17 queries on the first six unseen
contexts respectively. First to second scored block totals were 8→8,
13→8, 28→28 and 23→24. On the switch it made one wrong guess, abstained
once and then hit 14 times. On square it reset eight times, on alternate
15 times. The alternating order ties each context to one branch of the
schedule, which makes memorisation effective. The robust advantage failed.

Run `python discovery/D07/run.py` for all policy costs. Columns are stream,
method, total queries including training, scored queries, first six new
contexts, first and second scored blocks, affine predictions and resets.
Raw method fields are [guess or null, oracle replies, affine evaluations,
reset]. For guesses the first reply is equality. Any remaining digits are
least significant first. Candidate counts exclude ordinary table operations.

[Lean](../Queries.lean) verifies the decoder, checked guess and break-even
condition given honest answers. It does not prove the Python implementation.
