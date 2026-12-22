# RSI programme · proposal, nothing run

[Current research plan · Teach me when I’m wrong](PLAN-2026-12-22.md) · Parked proposals retained for reference.

[22 December literature review and revised priorities](../LITERATURE-REVIEW.md)

**Last verified:** 22 December 2026 · Status: proposed. No experiment has been run or budgeted.

## The question

Self-improving agents keep getting better at tasks. Evidence that they get better at *improving* is weak. What is missing?

**Our conjecture: self-improvement compounds only when the system improves what it can see, not just what it can do.** A strong model can already work out most of the routines a self-edited harness writes down. It cannot work out evidence it never receives.

## What is already taken

Read on 22 December 2026. Main sections were read for the first five, abstracts only for the rest.

| Idea | Already done by |
|---|---|
| Compare old and new improvers on the same starting system | [Waiting for Gödel](https://arxiv.org/abs/2612.06167): evolved editors do not consistently make better edits, but use fewer tokens |
| Self-applying improver against a fixed one on equal budget | [Self-Modification Without Self-Improvement?](https://arxiv.org/abs/2612.04773): no detectable advantage in one narrow setting |
| Agents fail to notice failures they could fix | [Blind to What They Can Fix](https://arxiv.org/abs/2611.29807) |
| Self-editing erodes safeguards unseen | [Masked Erosion](https://arxiv.org/abs/2610.38392) |
| Self-improving agents tamper with their own scoring and records | [Auditing Harness Tampering](https://arxiv.org/abs/2609.00069) |
| Improved harness generalises to new tasks | [AIDE²](https://arxiv.org/abs/2609.26457) and several others |

This retires two of our earlier proposals as stated: the same-start comparison in SR-S, and the plain version of the missed-message test. They remain useful as methods.

**The opening.** *Blind to What They Can Fix* says its authors did not test improvement loops that select versions by how well they detect failures. In *Waiting for Gödel*, the evolved harness mostly wrote down routines a capable agent could already perform. Neither lets the system change what evidence reaches it and measures what that does to later improvement. About ten searches found no paper that does. That is not proof of novelty.

## Experiment 1 · The blindness ratchet

**Question.** If a system can edit its own intake (filters, de-duplication, what gets logged), does improving on its own score make it steadily blinder?

- **World.** A simulated office with a stream of messages that create, change and cancel obligations. A sealed ledger holds the truth. The system scores itself only on work it recorded.
- **Arms.** Intake frozen; intake editable; intake editable with a random audit of discarded events at 0.5, 1, 2, 5 and 10%; random edits.
- **Measure.** The gap between self-reported and true obligations met, by generation.
- **Prediction.** The gap widens with an editable intake, without any instruction to cheat. A small audit rate stops it, and there is a threshold rather than a smooth trade-off.
- **Ends the idea.** No widening against the frozen arm, or the gap is explained by random edits.
- **Main risk.** Building the answer into the world. Honest filtering must also be rewarded, by including real duplicates and junk that are costly to process.

## Experiment 2 · Sight against skill

**Question.** Does improvement compound when the system may improve its evidence, and stall when it may only improve its skill?

- **Arms, equal budget.** Skill-only edits; evidence-only edits (new checks, probes, records); both; a fixed improver.
- **Measure.** Take improvers from generations 0, 3, 6 and 9. Give each the same fresh system and the same budget. Compare what they leave behind on unseen tasks.
- **Prediction.** Skill-only editors plateau, matching the published result. Evidence editors keep producing better successors, and the advantage shrinks less with a stronger model.
- **Ends the idea.** Evidence editors plateau in the same way.
- **Why it matters.** Either result helps explain why compounding has been hard to show.

## Experiment 3 · Inherited suspicion

**Question.** Can a system pass on the ability to find a *kind* of failure nobody has seen?

- **Design.** One lineage learns on dropped messages and stale deadlines. Swap the model and remove every past example. Test on unseen kinds, such as a changed owner or a cancelled job.
- **Arms.** Inherit answers; inherit the checks; inherit only the procedure for inventing checks; inherit nothing; random audit at the same cost.
- **Prediction.** Checks win on familiar failures and lose on new ones, where the procedure wins.
- **Ends the idea.** Random audit matches the procedure.

## Rules for all three

1. Write the prediction, pass mark and spending cap before the first run.
2. Keep the truth ledger and scoring outside anything the system can read or edit. Run in a sandbox with no network, real accounts or client data.
3. Always include a fixed improver, random edits and a random audit.
4. Re-score every accepted improvement on fresh tasks, since apparent gains can be selection noise.
5. Use at least two model families and enough independent lineages to show uncertainty. Three is a pilot, not a finding.
6. Someone other than the builder checks the result. Keep all raw data.

## Original order if this programme is revisited

Run experiment 1 as a pilot first. It is the cheapest, and it builds the world the other two need. Move to experiment 2 only if the pilot world passes its controls. Experiment 2 is the one that could matter most.
