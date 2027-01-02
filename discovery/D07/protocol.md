# D07 · When is a learned shortcut worth checking?

D02 had one universally useful probe. D04 favoured a supplied formula.
D05 learned frequencies that failed under reversal. Can we instead learn a
rule across tasks, test its prediction and discard it after a contradiction?
See [the earlier observations](../README.md). This extends those pilots.
No new literature review or novelty claim.

## Freeze before scoring

Each episode exposes a context x and hides a label y in 0..7. A query
either tests one proposed label or asks for one binary digit of y.
Up to four queries. Require exact identification. Never expose the schedule
or phase boundary to the learner. All methods pay for the first examples.
No random seeds. Stop after these four independent streams of 24 episodes.

* First eight contexts are 0,1,0,1,0,1,0,1. The law is (3x+1) mod 8.
* Next contexts are 2,3,4,5,6,7,0,1 twice. Continue the law, switch to
  (5x+6) mod 8, switch to (x²+2) mod 8, or alternate original and switched
  affine laws starting with the original.

The learner maintains all 32 odd-slope affine laws modulo eight. When
they agree, generate an equality query. Otherwise ask three bits. On a
miss ask three bits too. Keep only consistent laws, rebuilding from the
latest example if none survive. Compare with freezing the first unique
rule, a last-label cache per context, global most frequent label (smallest
tie), and always asking three bits. Equal query limits. Count candidate
evaluations separately, including resets. They are not free in practice.

Primary outcome is mean queries over the final 16 episodes per stream.
Require exact results and strict savings over bits and cache in every
stream to claim robust advantage. Report full costs, first visits to
unseen contexts and the two post-training blocks. Compare frozen and
updating versions to isolate adaptation. A tie on a stable stream does
not show continued learning. Any advantage may simply reflect our choice
of hypothesis class. The nonlinear and alternating streams test that risk.
This is an AI-assisted, hand-designed finite task. No external calls.
