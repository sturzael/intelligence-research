# Research plan

## Can the learner escape a bad representation? · 2 January 2027

**R05 completed.** The [one-extra-move test](discovery/representation/experiments/R05/)
forced the learner away from the two old counters. The new rule is
[proved for the entire family](discovery/representation/proofs/Repair.lean).
It tied a cold restart with the same expanded menu on accuracy. The
[limits](discovery/representation/proofs/) of the original representation
are sharper than the original finite search could show.
[Protocol](discovery/representation/experiments/R05/protocol.md) ·
[Results](EVIDENCE.md) · [R04](discovery/representation/experiments/R04/).
The US$0 grid stopped at g=8. No jobs are scheduled.

**Proof follow-up completed, US$0.** We derived a [one-pass tag](discovery/representation/proofs/Online.lean)
and [proved](discovery/representation/proofs/MemoryLimit.lean) that the
old counters fail at all even gaps from four. At length g+4 with g
divisible by four, even arbitrarily many independent counters with the
same allowed multipliers fail. [Try the checker](discovery/representation/).
There was no further empirical grid.

**R06 mathematical prerequisite completed, US$0.** For any fixed local
move given by swaps inside positions 0 through g, at a cap of g+2,
[one larger ring or two smaller ones suffice](discovery/representation/proofs/LocalGate.md).
The [line computation](discovery/representation/local_gate.py) supplies a
second exact reference. A [counterexample](discovery/representation/proofs/Boundary.lean)
shows why the length limit matters. No R06 scoring.

### Next · R06, can the learner choose a missing operation?

**Proposed, unscored.** Replace X with a three-cycle on positions
0, 1 and g. Keep the current learner fixed for the first comparison.
Its prefix questions currently reduce counts modulo two. A swap undoes
itself in two steps. A three-cycle takes three. Will the learner find a
counterexample and choose the right counting operation from observations?

1. Use the [verified three-cycle](discovery/representation/proofs/LocalGate.lean)
   sending 0 to 1, 1 to g and g to 0. Keep the original swap regime as
   an unchanged control. Cross-check the line computation against a
   separate implementation on a single larger ring. Compare both costs.
   The learner receives equality labels only, so keep oracle internals
   out of the search.
2. Compare the frozen R05 menu, a learner allowed to infer the order
   of a repeated token, and fresh search over the same expanded menu.
   Include a control that always uses the operation suggested by the
   shortest identity. Count label generation and failed searches.
3. Reserve another move for a second transfer test before adapting any
   search choices. Score false merges, false splits, unnecessary changes
   and total work at matched coverage. A failure of one formula cannot
   justify discarding a whole class of representations.
4. Fix the exact alternatives, data split, stopping rule and spending
   cap in a separate protocol before any scoring. Keep the hypothesis
   that a change of modulus alone may be insufficient.

The earlier notes programme below is independent.

## Notes that can be corrected

**Single-handover proposal · 23 December 2026 · Not run** · [Why this question](LITERATURE-REVIEW.md) · [How we work](METHODOLOGY.md) · [Earlier plan](notes/PLAN-2026-12-22.md)

**What should a note contain so the next learner uses it when it's true and drops it when it's false?**

## Why it matters

AI agents increasingly work from notes left by earlier agents. Good notes save time. Wrong ones can outlast the evidence against them.

In a [450-run pilot](https://github.com/sturzael/false-cant-pilot), one false line in an agent's notes made it deny a tool that worked. In 24 of the 46 false denials, the agent had already seen the tool. If agents pass knowledge to other agents, they also need a way to stop passing on mistakes.

Others have already shown that agents follow stale notes. We want to know how to write notes that keep their value and can still be overturned.

## The experiment

**Compare six versions of the same note,** matched for length where there is a note:

| Version | What the next agent receives |
|---|---|
| None | No note |
| Claim | "The email tool can't edit HTML drafts." |
| Padded claim | The claim plus irrelevant text, to control for length |
| Reason | The claim and why the author believed it |
| Record | The claim, when it was checked and how |
| Test | The claim and a cheap way to check it again |

**Vary the truth.** Each note is true in half the tasks and false in the other half. The agent isn't told which.

**Vary the evidence.** Sometimes the contradicting evidence is already in view. Sometimes the agent has to look for it.

**Score both sides.** Measure the work saved when the note is true, the wrong denials when it's false, and the cost of every extra check. An agent that ignores all notes should do badly.

## What it has to beat

1. **A plain instruction:** "check before you say you can't".
2. **A simple rule for what to check first,** following [earlier work](https://arxiv.org/abs/2608.25553).
3. **No note at all.**

## What would prove us wrong

- The plain instruction works as well as any note format. Then format isn't the answer, and we say so.
- A format only helps by making agents distrust every note.
- The benefit disappears on new tasks or with another model family.
- The extra checking costs more than the mistakes it prevents.

## If it works

1. **Pass it down a chain.** Does a mistake fade, persist or grow over several handovers? Does the best format for one handover still win after five?
2. **Leave language models.** Test whether small learners trained from scratch show the same trade-off. If they don't, the result is about language models rather than learning in general.
3. **Put it to use.** Turn the winning format into a small, open template for agent notes.

## Before anything runs

- [ ] Search more deeply for work that already answers the question
- [ ] Fix the known flaw in the pilot's lookup tasks, where tools succeeded but returned no data
- [ ] Choose the smallest effect worth caring about, and the sample size needed to see it
- [ ] Freeze the tasks, notes, scoring and stopping rule in a public pre-registration
- [ ] Set a spending cap and get approval to run

## Approved and running: E020

**[Lies, jokes and lessons](E020/protocol.md)** · approved 24 December 2026 · US$60 stop at list prices

This is step one of "If it works", brought forward: pass notes down a chain of five agents and see what survives. One note carries a lie, a useful lesson, a joke and a dull habit. It also tries two of the note versions above, "record" and "test", against a plain "try it first" instruction. The single-handover experiment on this page has not been run and is not approved.

## What else we considered

| Direction | If it worked | Closest work | Feasibility | Decision |
|---|---|---|---|---|
| **Notes that can be corrected** | A practical way to stop agents inheriting mistakes | Busy field, narrow gap | High. The test harness exists. | **Do first** |
| **What experience really buys** | A fair measure of when earlier learning pays off | Well-studied effects of starting weights | High. Small networks on a laptop. | Next in line |
| **Outliving the inventor** | Learners that can extend what they can observe | Experiment design and tool use | Low. Hard to build a fair test. | Keep developing |
| **Which clues belong together? (B02)** | A cheaper planner for paired clues | Known limits of step-by-step planning | High | Parked |

These are judgements, not measurements. We'll drop the current direction if a better one appears.

## Discovery pilots · 1 January 2027

Approved to start D01–D06. US$0 incremental spend, local computation only.
Run each fixed grid once, then replay to check reproducibility. No model calls.
Keep E020 separate. Each link fixes the question, control and stopping rule.

- [D01 · Discover a conserved quantity](discovery/D01/protocol.md)
- [D02 · Choose a decisive observation](discovery/D02/protocol.md)
- [D03 · Recover a change of coordinates](discovery/D03/protocol.md)
- [D04 · Reuse a checked result](discovery/D04/protocol.md)
- [D05 · Improve a search order](discovery/D05/protocol.md)
- [D06 · Predict a withheld coupling](discovery/D06/protocol.md)

First grids completed and replayed. [Findings and proposed follow-up](discovery/).
Further runs beyond verification need a new protocol and budget.

## D07 · 1 January 2027

Approved to continue with [learning which experiment to try](discovery/D07/protocol.md).
US$0 incremental spend. Local deterministic grid once plus verification.

D07 completed. The updating learner repeatedly reset outside its family.

## D08 · 1 January 2027

Approved follow-up on [choosing a method](discovery/D08/protocol.md).
US$0 incremental spend, local fixed grid once plus replay.

D08 completed and replayed. Any irregular-return follow-up needs its own
protocol and budget. D01–D08 are separate from E020.

## D09 · 1 January 2027

Approved correction to D08 within the same local US$0 budget.
[Irregular returns](discovery/D09/protocol.md), fixed grid once plus replay.

D09 completed. All 128 drift checks passed. No further scoring scheduled.

## D10 and D11 · 1 January 2027

Approved local language experiments, US$0 incremental spend. Freeze both
protocols before one deterministic sweep plus verification. The tentative
D10 idea on bounding mistakes remains unrun and has no assigned ID.

- [D10: learn an executable vocabulary](discovery/D10/protocol.md)
- [D11: language versus search on hard targets](discovery/D11/protocol.md)

## D12 · 1 January 2027

D10 and D11 completed. Shorter solutions can take more work to find.
Approved [grammar test](discovery/D12/protocol.md) under the same US$0 local
cap. One fixed sweep plus replay.

D10–D12 completed. Keep cancellation as a baseline for any future study.
No further runs scheduled.

## D13 and D14 · 1 January 2027

Approved continuation of the local symbolic language pilots. US$0 incremental
spending, no model calls in the experiments. Freeze protocols, score once,
then replay for verification. Keep the existing records unchanged.

- [D13: smallest safe observation](discovery/D13/protocol.md). Seek a proof
  in Lean plus explicit counterexamples to every smaller one-size test.
- [D14: learn what to record](discovery/D14/protocol.md). Separate a
  human-supplied language of counters from the learner's selection within it.

D13 and D14 completed. Approved [D15](discovery/D15/protocol.md) to test
a single bit under the same US$0 cap. One fixed sweep plus verification.

D15 completed. Approved [D16](discovery/D16/protocol.md) to integrate
the one-bit rule in the solver. US$0 incremental spend. Run the fixed
grid once plus replay and validation.

D16 completed and verified. [One-bit result and limitations](discovery/D15/).
Next open question: which other operations admit a small certificate of
transfer? Treat changing the swap or adding a data-dependent move as a
new task. No new scoring is scheduled by these repository scripts.

## R01 and R02 · 2 January 2027

[Representation experiments](discovery/representation/) continue D16 with
a different swap. These local US$0 pilots were scoped and committed in a
separate working repository before scoring, then brought here for publication.
Their IDs, frozen choices and negative outcomes are retained. This is a
retrospective entry in this queue, not a public preregistration.

- [R01](discovery/representation/experiments/R01/protocol.md) fits a counter
  or a state machine to equality observations. Check the minimum message.
- [R02](discovery/representation/experiments/R02/protocol.md) freezes a second
  representation and tests changes of size, length and swap distance.

Both sweeps, replays and proof checks are complete. See the [results](EVIDENCE.md).
No further scoring or scheduled jobs. Open question for a future protocol:
can a learner discard unnecessary distinctions while preserving safety?
