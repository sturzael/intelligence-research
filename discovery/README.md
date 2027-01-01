# When can a learner trust a rule?

Three examples can agree with a false rule. A better observation can expose it.
A proof can establish when a rule holds, provided the assumptions describe the world.
The [one-bit result](D15/) grew out of a failure in D12. The [review and follow-up experiments](representation/) show what happens when the swap changes.

## Try a rule

On nine tiles, eight left rotations and one right rotation look identical.
The checker finds a larger counterexample. In the second command the two
rotations cancel, leaving the same swap. Run from the repository root.

```sh
python -B discovery/check_rule.py LLLLLLLL R
python -B discovery/check_rule.py LRS S
```

**L** rotates left, **R** rotates right and **S** swaps the first two tiles.
The checker tests the order and one bit on a list one tile longer than
the longer program (minimum four). On success it uses D15 plus
`counted_transfer` to include size d as well. A rejection gives one
actual witness, which need not be the smallest.

## Results

| Pilot | Observation | What to test next |
|---|---|---|
| [D01](D01/) | Three examples identified one conserved quantity in each of 11 worlds. | Hide the form of the answer. |
| [D02](D02/) | A fixed probe matched the planner. | Move the informative probe between worlds. |
| [D03](D03/) | A change of coordinates simplified all nine worlds. | Hold out a different kind of transformation. |
| [D04](D04/) | A direct formula beat the cache. | Test selection among many rules with overlapping domains. |
| [D05](D05/) | Reordering helped familiar targets and hurt reversed ones. | Test whether detecting a change pays for itself. |
| [D06](D06/) | All three one-loop calculations missed the specified band. | Quantify uncertainty from omitted corrections. |
| [D07](D07/) | Updating beat freezing after one switch but failed on a square law. | Choose among methods using feedback. |
| [D08](D08/) | Recent costs beat all controls in one of four families. | Separate the memory window from the period of the world. |
| [D09](D09/) | The sole strict win disappeared with irregular returns. | Test a cost bound against a fixed fallback. |
| [D10](D10/) | Shorter programs increased search work. | Compare search direction. |
| [D11](D11/) | Two-ended search solved more hard tasks. | Try removing redundant choices. |
| [D12](D12/) | Checking learned rules restored coverage but tied simple cancellation on hard solves. | Charge for deciding which rules to keep. |
| [D13](D13/) | A signed count reduced the exact test size from 2d+1 to d. | Learn the count from examples. |
| [D14](D14/) | Small counter searches recovered the right weights. | Reduce the message to one bit. |
| [D15](D15/) | The sign alone works at d+1, optimal for a single bit. | Put it into the solver. |
| [D16](D16/) | All 408,240 distances survived transfer. Refitting took fewer moves. | Test a different operation. |

## Changing the swap

[R01 through R03](representation/) have their own [verifier](representation/verify.py). Run `python3 -B discovery/representation/verify.py` from the repository root. The D-series runner below is unchanged.

## Reproduce

From the repository root run `python -B discovery/replay.py` with Python 3.12
and Lean 4.24.0 on PATH. No Python dependencies or Mathlib required.
The runner checks all five Lean files, reruns sixteen grids and compares each line
with the saved JSON. Recording uses exclusive creation and cannot overwrite results.
Each folder contains the protocol, generator, raw observations and interpretation.
All grids are exhaustive within their stated bounds. There is no random seed.
Counts measure queries or candidate evaluations, not elapsed time or model tokens.
The scripts use no paid APIs. AI assisted design, coding and review. No humans
or models were tested. The earlier k=3 worked example informed these tasks.

## Proof boundary

[HiddenLaw.lean](HiddenLaw.lean) checks identification for k=3, conservation
for every integer k and every step, and a counterexample to inferring the
world from samples alone. [Checks.lean](Checks.lean) checks the separating
probe, coordinate identities and coverage under permutation. These are
mathematical statements. Python implements the searches separately.
The proofs do not certify that implementation or the physics assumptions.

[Cutoff.lean](Cutoff.lean) proves the thresholds above in a cursor model
and checks its index semantics. The direct simulator is also compared
with a second implementation. See [the proof outline](D15/) for scope.

## Next question

D09 varied return times. Can a learner bound the extra queries spent on
failed guesses relative to always asking three bits? See [the work queue](../PLAN.md).

Run `python -B discovery/test_queries.py` from the root for exhaustive
guess checks and a check that choices use only preceding costs.

## Language experiments

Run `python -B discovery/report.py` to summarise D10–D16.
[Queries.lean](Queries.lean) verifies D07 decoding and break-even cost.
[Language.lean](Language.lean) verifies word expansion, cost and relabelling.
These experiments use executable programs for a tile solver. They do not
measure how language models reason. D10 and D11 share [the solver](vocabulary.py).

Run `python -B discovery/test_transfer.py` to independently enumerate D14
pairs by following tile indices, check the finite witnesses and compare
the compiled filter with direct substring matching through length nine.
Run `lean -t0 -DwarningAsError=true discovery/Cutoff.lean` for the focused
proof check. All runs used Lean 4.24.0 or Python 3.12 without Mathlib or
third-party Python dependencies.
