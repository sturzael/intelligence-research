# Can a grammar remove redundant work without erasing paths?

[D10](../D10/) expanded the choice set and search costs rose. Try the
opposite. No additional prior-work review. This is a sensitivity test
informed by D10 and D11, with no claim of novelty.

Train on size 5. Enumerate all primitive strings of lengths 2 through 6.
Forbid a string when a shorter or earlier equal-length program has the
same action. Compare raw transfer with a guard that retains a prohibition
only if its specific replacement works on the ordered list at deployment
size. This suffices for all distinct relabellings since moves are positional.
Count calibration work separately. Controls: no grammar and cancelling
adjacent inverses only. Apply the suffix filter before state expansion.

On 6 and 7 compare all reachable states and distances against unrestricted
forward BFS. At size 7 also replay D11 hard and broad tasks with two-ended
search at 3,000 attempted moves. Apply the same grammar to the local
direction of each search. Count filter attempts separately. Require exact
distances, lower deployment sweep cost including calibration at both sizes,
more hard solves than inverse pruning and no broad loss for a win.
Training amortisation and filter overhead could erase gains. One run per
cell, no randomness, no paid calls. No post-hoc tuning.
