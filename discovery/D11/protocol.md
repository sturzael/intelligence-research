# Can search direction explain more than vocabulary?

[D10](../D10/protocol.md) tests a simplified version of library learning
(see its prior-work note). Here all operations are reversible. A simple
rival is to search from both ends, expanding the smaller frontier by layer
with ties forward. Reverse edges use inverse words at the same cost.

Take the last 64 primitive BFS discoveries at size 7 and every 79th
discovery starting at index 1 (zero-based) up to 64 as a broad control.
Selection favours a change from the original order. These slices overlap
and are descriptive. Compare primitives, frequency and cost-trained D10
vocabularies, each with forward and two-ended search. Same 3,000 primitive
applications per target, duplicates included. Do not charge verification
or frontier bookkeeping to that budget. Replay every solution from scratch.
Require more hard solves than primitive search in both directions and no
loss on the broad slice to credit vocabulary. A ceiling is inconclusive.
Stop after the fixed grid. No RNG, no paid calls, no language model tested.
