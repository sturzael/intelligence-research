# When can a learner trust a rule?

Three examples can agree with a false rule. A better observation can expose it.
A proof can establish when a rule holds, provided the assumptions describe the world.
These eight local pilots test different parts of that process.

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

## Reproduce

From the repository root run `python -B discovery/replay.py` with Python 3.12
and Lean 4.24.0 on PATH. No Python dependencies or Mathlib required.
The runner checks all three Lean files, reruns eight grids and compares each line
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

## Next question

D07 and D08 let a learner test inherited guesses. The next question is
whether it can recognise which evidence has expired when contexts return
at irregular intervals. Compare against a cache and a fixed query policy,
charge for internal computation and avoid synchronising changes to the
learner's memory window. See [the work queue](../PLAN.md).

Run `python -B discovery/test_queries.py` from the root for exhaustive
guess checks and a check that choices use only preceding costs.
