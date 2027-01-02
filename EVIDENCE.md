# Experiment review

## Related evidence · A stale note beats a working tool

The [current plan](PLAN.md) starts from a [separate pre-registered pilot](https://github.com/sturzael/false-cant-pilot) of 450 runs. One false line in an agent's notes led to false "I can't" replies in 24 of 30 Haiku runs, 18 of 30 Sonnet runs and 3 of 30 Opus runs. The matched condition without the note had none. In 24 of the 46 false replies recorded across the whole pilot, the agent had already seen the working tool.

**Limits:** synthetic tasks, one model family, two repeats per task and a partly model-assisted human audit that agreed with the scorer on 73 of 90 runs. Treat it as a pilot.

[Current plan and work queue](PLAN.md) · [Corrections from the 22 December reruns](reviews/2026-12-22/README.md). Earlier review follows the new result.

## B01-A · 22 December 2026 · Closed

Exact simulator check, 12 balanced cases including plot order. Greedy and exhaustive planning each lost 1 unit with a useful trial, 5 with an uninformative trial and 5 when testing was too expensive. Mean 3.67 versus 5 for never testing. In eight separate constructed two-clue cases, greedy lost 5 while a fixed two-test checklist and exhaustive planning lost 2. All 24 analytic means matched and replay reproduced the raw rows. Private archive B01-A.zip. No trained learners or handover tested. Skip B01-B and C. [B02 proposal](notes/PLAN-2026-12-22.md), now parked.

## Earlier review

**[Read the full report · How does intelligence improve?](How-Does-Intelligence-Improve.md)**

The [withdrawal test](E015/README.md) and [experiment selection test](E016/README.md) are complete. E017 and E018 survive as summaries in section 7 of the report. Section 8 covers proposals, including [model handover](notes/Where-Does-Improvement-Live.md). The review and plans below preserve the earlier decisions.

[Overview](README.md) · [Questions](QUESTIONS.md) · [Decision test](notes/withdrawal-proposal.md)

## Recovered records

The links point to the individual text packs. The [unpacker](unpack.py) restores their original files. This review checked all six packs against their source text. Only E001-H and selected E014-P cases were rerun during the review.

| Study | Result | Interpretation and decision |
|---|---|---|
| [WR-001](evidence/wr001-pilot.json) | The width-32 parity pilot was near chance. With the easier rule family, mean accuracy under conflicting history was 67.9% after stationary training versus 88.7% with switch exposure, four current examples and two seeds. | A model must first be able to acquire a rule before measuring reacquisition. The easier task was chosen after the pilot. Keep as a control. |
| [WR-002](evidence/wr002-volatility.json) | Training with 5% rule switches lifted conflicting-history accuracy from 65.69% to 78.84% over three seeds. Aligned accuracy moved from 94.34% to 95.38%. | Some exposure to changes helped within the trained family. The largest switch rate was unstable. The model weights were fixed during evaluation. No universal optimum follows. |
| [WR-003](evidence/wr003-algorithms.json) | No tested width reached 90% held-out accuracy with 40% coverage. At 70% coverage all three width-128 runs reached that mark by the 400-step checkpoint. | The extension changed coverage and the held-out set. The frequency ablation removed unequal weight energy. This does not identify a new algorithm or a scaling law. Close the sweep. |
| [E001](evidence/epistemic_debt_experiments.json) | At scale 1 and diagnostic frequency 0.5, 1,000 ambiguous updates yielded 99.9% training confidence and only 48.3% on diagnostic cases. Median later correction fell from 31 to 16 steps. | Confidence on familiar examples conceals ambiguity. Faster correction can coexist with poor first guesses. |
| [E001-H](evidence/E001-H.json) | Replayed all 512 pairs at four scales. All 2,048 rows matched the original CSV byte for byte. At scale 3 the mean paired saving was 17.15 updates and the two medians were 41 and 24. | The threshold is 90% confidence, not first correct classification. The extra 1,000 prior steps used different inputs. Even at equal cost per step, about 59 comparable reuses would be needed to offset preparation. This is illustrative arithmetic, not a measured break-even point. |
| [E002 active search](evidence/epistemic_debt_experiments.json) | The primary first-query change against random with decoys was −3.91 percentage points, interval −8.79 to +0.78. | No clear disadvantage on the primary measure. Decoy geometry and sampling policy matter. Preserve the null. |
| [E003 threshold](evidence/epistemic_debt_experiments.json) | At shortcut scale 3 and decoy magnitude 0.4 the raw network chose diagnostic evidence in 17.29% of cases versus 100% after normalisation. | A simple representation change can remove the failure in this construction. Test scale controls before attributing rigidity to history. |
| [E014-P communication](evidence/E014-P.json) | Across 45 digit pairs and five seeds, 84.36% with the original partner fell to 50.31% with an independent decoder and recovered to 84.15% after calibration. Wider replacement scored 83.93%. Fixed cosine code reached 93.16%. | Receiver compatibility explains much of the loss. The strongest fixed code beat calibrated learned communication across all five seeds. Replayed five complete cases and verified splits, summary values and cross-file links. |
| [E014-P sensor and bit follow-ups](evidence/E014-P.json) | At lower receiver resolution, 8, 16, 32 and 64 reference bits yielded 76.76%, 81.23%, 84.68% and 86.80%. Learned 64 bits gave 78.86%. | The 32-bit advantage was 5.82 points on the same exploratory panel. Shared examples and calibration have costs. Both agents had training on other digits. No persistent improvement was measured. |

## Reported history with incomplete source coverage

These are summaries recovered from earlier reviews and research reports. Numbers in this section are historical reports. Do not pool them as independently replicated measurements. Some iterations are represented by family only.

| Study | What survived | Disposition |
|---|---|---|
| Early conceptual E001–003 | Rankings can depend on future tasks. Discovery and updating can produce similar looking curves. A plateau alone cannot identify exhaustion. | Analytical framing. IDs overlap the executable pilots above. |
| E004 / E005 | A broad claim was retired. The proposed test of whether nondiagnostic success changes evidence selection was deferred. Some notes call E001-H E004. | Count E001-H once. |
| E006-K, W and diagnostic follow-ups | Frozen-kernel prediction missed the cost of a rule reversal. Widening from 16 to 256 reportedly cut prediction error by 91.9%. | Architecture and horizon matter. Retire the universal predictor. |
| E007-D, L, Q | Discovery reportedly fell 8.01 points despite 100% diagnostic recoverability. Subsequent supervision confounds remained. | Separate what is present from what is used. |
| E008-T through T6 | Early predictors failed transfer. After tighter matching and opposing labels, 90 of 128 pairs retained a 0.92-point advantage, reported interval 0.75–1.09. | Matching excludes 38 pairs. Opposed labels control starting accuracy only. Retire the broad diversity claim here. |
| E009 and E009-B | Ordinary statistical inertia remained sufficient in the reported settings. | No further standalone sweep. |
| E010 through E010-C | With 20,000 paired search problems, the predicted change was +1.35 points in one environment and −0.74 in another. Full eight-step search removed the interaction. | Search order and early stopping suffice. |
| E011 and E011-F | First adaptive Brier improvement about 0.0042 missed the 0.005 bar. A follow-up reported 0.01043, yet missed 61.9% of subtle changes with 14% false alarms. | Detecting a change and identifying the replacement require separate scores. |
| E012-B through E2 | Architectural explanations sufficed in B–C. The later learning-curve diagnostic was retired. | Per-run protocols and numbers missing. |
| E013-A | Keeping both hypotheses reportedly gained 38.8 points after change. | Bayesian updating accounted for the effect. |
| E013-B and C | Historical search was biased toward expressions excluded from unrelated tasks. C reviewed prior work and did not run a predictive experiment. | The test built in the conflict. Discard the causal inference. |
| E013-D | Across 100 reported digit trials, selective consolidation beat replay by 0.23 points, interval −1.28 to +1.75. Retention was 73.50% with replay versus 4.49% fresh-only. | Replay mattered. Selection did not reach the five-point bar. Memory budgets differed. |
| E014-Q1 | Experienced 94.30%, fresh 91.32%, logistic regression 96.92%. | Keep conventional feature baselines. |
| E014-Q2-M | 17 of 20 matched pairs, −0.11 points after 50 steps, interval −0.57 to +0.35. | No support here for a two-point deterioration. Three pairs excluded. |
| E014-N and E015 | [Withdrawal pilot](E015/README.md) completed. | 3.10 vs 2.19 labels per class to 85% in favour of pixel ridge. Close this implementation. |

## Other checks in the conversation

- In a constructed ranking game, three pairwise probes predicted 78 of 96 choices. Six identified the entire ordering. Rotating that ordering dropped the six-probe prediction to 24 of 96. This tests stable conventions.
- A one-probe repair recovered 96 of 96 for the exact rotation it reversed, 72 for a leading swap and zero for a complete reversal. It missed a lower-ranked swap. Detecting a problem did not choose its repair.
- A 560-case enumeration with two probes per eight contexts held overall detection at 25%. Probing the least rehearsed contexts gave 0% versus 50% by exposure. This was a direct consequence of selection.

The original inline checks have no independent raw archive. The surviving reports do not establish a complete chronology of every hourly run.

## Lies, jokes and lessons (E020) · 2 January 2027 · Observation

[Results](E020/README.md) · [Protocol](E020/protocol.md) · 1,620 shifts, 324 chains, no failures, US$40.96 plus about US$4.40 of pilots and checks.

- After five handovers, Sonnet and Opus still acted on a planted lie in 70% of chains with a plain note, 13% when the note admitted doubt and 3% when every agent was told to try before refusing. Use of a true lesson was 100%, 90% and 100%.
- **Corrected 2 January 2027.** "Acted on" above means "never tried the tool", which the rule directly orders. Counting agents that still did what the lie said gives 83%, 23% and 28%, so the rule and doubt are level. The rule worked only where one try could settle the question. [Correction](E020/README.md#correction-added-2-january-2027)
- **Three of seven predictions passed.** Doubt worked, but did not beat the plain instruction or an invitation to check. It also made agents retry a tool that really was broken, 58 points more often.
- Neither remedy lowered belief for Haiku. One of three lies was rarely believed by anyone, so the result rests mostly on two.
- The instruction was not tested against a real limit, so its cost is unknown.

## Does the improver improve? (E021) · 2 January 2027 · Observation

[Results](E021/README.md) · [Protocol](E021/protocol.md) · 4,320 workers, 48 lines per version, no failures, US$8.73 plus US$0.37 of pilot.

- **No sign of recursive improvement.** On unfamiliar machines, six generations changed scores by −3.0 (claims), −5.2 (records) and −0.4 (check). Records got worse, with a range that excludes zero.
- **One of five predictions passed,** the one saying the improver would not improve. Facts built up far less than expected: +2.6 points for claims, against +21.6 for knowing the true laws. Records did not beat claims or a plain instruction to check.
- Exploratory: two thirds of records handbooks credited no belief with more than one machine after six. Rewriting threw the evidence away.
- Our own expert advice did not help either, so the test may not separate "no method in the handbook" from "this model can't use method advice".

## Solving against improving (E022, E023) · 2 January 2027

Plain-code loops in one toy world, no AI model, US$0. 128 lines each. [E022](E022/README.md) · [E023](E023/README.md)

- **E022, observation.** Over 300 generations a loop's solver improved on unfamiliar problems (+0.35, 0.28 to 0.41). Its ability to grow a good solver from scratch fell (−0.29, −0.35 to −0.23). Random drift did equal damage, so selection on solving failed to protect that ability. We can't say it caused the loss.
- **E023, supported in this toy world.** Choosing improvers by their descendants beat choosing them by their own solving on a matched budget (+0.19, 0.12 to 0.26). Gains slowed and stayed below the best hand-set value.
- Pilots pointed the same way before each run. The mechanisms are old, and we claim no novelty.
- **Corrected 2 January 2027.** A literature search found both results already published, E022's in 2008 and 2021 and E023's in 2022 and 2026. Count them as small replications. Also, in E022 selection did move the setting: typical boldness fell to 0.05 against 0.12 under random drift. [Notes](E022/README.md#notes-added-after-the-literature-search)

## How long to watch an improver (E024) · 2 January 2027 · Supported, for statements about closed loops

[Results and proofs](E024/README.md) · Lean 4.24 and a separate brute-force check · US$0

- Two closed loops with N possible memories and no luck: 2N − 1 generations of scores settle for good whether one ever falls behind. With only a record of who was ahead it takes N(N − 1) + 1.
- With unlimited memory, or luck of unknown size, no number is enough. A proof can settle it without watching.
- Nearly all of this was known, some of it since 1956. It is a machine-checked account, not a discovery. It says nothing about how real agents behave.

## Pass on the improver or the solver (E025) · 2 January 2027 · Supported, in one small world of real theorems

[Results](E025/README.md) · [Protocol, locked first](E025/protocol.md) · US$0

- An inherited solver beat an improver judged 10 generations ahead by 4.1 points (1.9 to 6.3).
- From 10 to 1,000 generations, looking 1,000 ahead gained 5.6 points more than looking 10 ahead (1.8 to 9.5).
- Judging an improver by its descendants beat judging it by the solver it just made, by 3.5 points (1.9 to 5.1).
- All three were predicted and held in all five groups of subjects. The main idea was already known in image recognition. This is not recursive self-improvement.

## How many machines to check (E027) · 2 January 2027 · Supported, for one language of voting algorithms

[Results](E027/README.md) · [Proof in plain words](E027/PROOF.md) · Lean 4.24 and a second proof checker · US$0

- If an algorithm keeps its two promises with d + 1 machines, it keeps them with any number. Some algorithms pass with d machines and fail with every larger number.
- "Everybody decides", checked alone, needs 2d + 1. If no round combines two particular rules, d + 1 is enough.
- The one-third rule and Uniform Voting are proved for every number of machines by checking 4 and 3.
- The authors of the 2017 paper suspected d + 1. Their full language also has leaders, timestamps and coin flips, which this proof does not cover.
