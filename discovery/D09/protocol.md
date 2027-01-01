# D09 · Does the result survive irregular returns?

[D08](../D08/) accidentally synchronised drift with the return period.
Keep the learner, budgets, labels and controls unchanged. Replace only the
context schedule after the first block. For each offset add 1, 4, 2
modulo 8 to the next three blocks respectively. Within each block each
context still appears once. Thus all consecutive return gaps differ from
eight, and a time-dependent label should always change between successive
scored visits in drift. Check all 128 such pairs. No random seeds.

Repeat all 32 streams, 32 episodes each. Stop there. Score exactness and
pooled query totals over the last 24 episodes, including a separate
training-inclusive total. Require strict wins against every D08 control
in each family. Compare drift memory cost with D08. If it rises but the
selector still loses, desynchronisation alone cannot establish robustness.
This is a sensitivity analysis designed after seeing D08. No new papers
reviewed. No independent replication claim.
