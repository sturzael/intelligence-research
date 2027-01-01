# Research plan

## What should a learner keep? · 2 January 2027

**R03 completed.** With two inherited counters and the swap distance, a
learner chose a two-bit rule that is exact for every gap g ≥ 3 in the
opposite-swap family. [Result and failures](discovery/representation/experiments/R03/) ·
[Proofs](discovery/representation/proofs/) · [Evidence](EVIDENCE.md).
The approved US$0 scope was one fixed sweep and verification. The fits
were frozen before transfer. No further runs are scheduled.

### Next · Can it discover what to count?

**R04 · approved, US$0.** [Frozen protocol](discovery/representation/experiments/R04/protocol.md).
One local CPU sweep, verification and proof attempts. Stop at gap 11,
with no model calls, paid services or scheduled jobs.
Supply only token strings, g and pair labels.
Remove the two counter updates as well as the final comparison formula.
The learner must choose both. First try a bounded family of two integer
registers with token-specific affine updates. Each coefficient comes from
−1, 0 or 1. Allow the R03 output grammar. Count the work it takes to
reject candidates and obtain labels, including unsuccessful searches.

- **Train** on gaps 3–5. Rename L, R and X in all six ways and hide their
  meanings. Permutations test sensitivity to naming and search order.
  They are dependent controls, not six independent domains.
- **Freeze** the learner, cost cap and tie-break before evaluation. Hide
  the old formulas, test labels and verifier implementation from the
  search. Distinguish inherited public knowledge from learner input.
- **Compare** against the fixed R03 counters, two ordinary additive
  counters and a search with the same budget in random order. The R03
  solution is a known upper bound, so recovery alone cannot beat its
  accuracy. Report time to an exact candidate, attempts and peak memory.
- **Test** gaps 6–10 as regression checks, with a fresh gap beyond 10.
  A single false merge or split defeats exact transfer. Require a Lean
  certificate for any all-gap claim. On the four-tile exception the
  learner should report that two bits cannot suffice and exhibit the
  six conflicting programs.
- **If selection fails**, find a pair on which surviving rules disagree.
  Compare actively requesting its label with a random additional label.
  Keep evaluation data out of both selection procedures.

### Then · Does the method work beyond the construction we know?

**Proposed.** Lock the search before revealing a new operation or move
limit. A separate evaluation should generate the labels. A useful result
requires correct decisions on unseen cases or an explicit witness that
the representation is insufficient. Compare end-to-end cost with a
direct solver before claiming practical savings. Publish failures too.

Each proposed study needs its own protocol and budget before scoring.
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
