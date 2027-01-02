# E029: Do leaders and timestamps change the answer?

**Checkpoint, 2 January 2027. Accepted by Lean 4.24.0. Review in progress, so treat the wording below as provisional.**

[E027](../E027/) proved that checking d + 1 machines settles a voting algorithm for every number of machines, in the basic language of a 2017 paper. This folder proves the same for algorithms with leaders and timestamps, the kind Paxos belongs to: `led_cutoff` in [LCutoff.lean](lean/LCutoff.lean).

Still to do: compare the definitions with the paper, run other proof checkers, apply it to Paxos, try to break it, search for prior work.

```sh
bash E029/lean/build.sh
```
