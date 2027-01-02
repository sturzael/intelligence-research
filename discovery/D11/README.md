# Observation · Search direction mattered more

Solved out of 64 per slice under 3,000 primitive applications per target.

| Vocabulary | Forward hard | Both hard | Forward broad | Both broad |
|---|---:|---:|---:|---:|
| Primitive | 0 | 53 | 19 | 64 |
| Frequent | 0 | 41 | 14 | 64 |
| Cost-trained | 0 | 55 | 13 | 64 |

The proposed vocabulary criterion failed. The hard set was selected
from the end of primitive forward search, so the zero is expected.
The two extra hard solves in one direction don't establish a general gain.
On the broad slice, two-ended search averaged 641 moves for primitives
versus 869 for cost-trained words. Raw trials store the expanded path
(null for failure) and attempted moves. Training costs are in [D10](../D10/).
