# Observation · No sustained improvement

Mean probes per target after round three, excluding training:

| Sequence | Learned | Ascending | Centre first |
|---|---:|---:|---:|
| Similar | 2 | 10 | 9 |
| Reversed | 5 | 2 | 8 |
| Uniform | 6 | 6 | 6 |

Training cost 40 + 7 + 7 probes. All gains appeared after round one.
Evaluation never updated counts. The similar sequence reused training
targets in a different order. A full uniform sweep always has mean six
for any permutation. Only the ordering changes and no code is rewritten.
