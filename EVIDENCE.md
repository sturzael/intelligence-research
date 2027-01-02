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

## Discovery pilots · 1 January 2027 · Observation

[Protocols, raw data, code and proof scope](discovery/). Deterministic toy
tasks and one numerical reproduction. No claim of autonomous discovery.

| Pilot | Outcome |
|---|---|
| [D01](discovery/D01/) | Unique restricted fit in 11/11 worlds. |
| [D02](discovery/D02/) | Planner tied a fixed query at 33/33. |
| [D03](discovery/D03/) | Supplied shear family made 0/864 test errors. |
| [D04](discovery/D04/) | Formula 24 operations, cache 2,221, fresh search 4,056. |
| [D05](discovery/D05/) | Reversal cost 5 probes per target versus 2 for ascending. |
| [D06](discovery/D06/) | 0/3 within the specified experimental band before rounding. |

## Choosing a test · 1 January 2027 · Observation

- [D07](discovery/D07/) recovered after a single switch (21 queries versus
  64 frozen), but lost to memory on square and alternating streams.
- [D08](discovery/D08/) selected methods from prior costs and beat all
  controls in one of four families. Drift repeated context answers due
  to the period. Rotations are correlated. No general advantage established.
- [D09](discovery/D09/) varied return times. All 128 scored drift returns
  changed label. The selector lost its sole strict win, and on drift it
  cost 608 queries against 576 for the fixed three-bit method.

## Executable language · 1 January 2027 · Observation

- [D10](discovery/D10/) shortened seven-tile solutions by 37% while move
  applications rose 88% for the cost-trained library.
- [D11](discovery/D11/) solved 53/64 hard targets with primitive two-ended
  search and 55 with cost-trained words. Forward search solved none.
- [D12](discovery/D12/) solved 64/64 hard targets with unchecked rules
  but missed 1,744 of 5,040 targets in forward search. Checked rules
  restored all distances and tied inverse cancellation on hard solves.

## What a program needs to remember · 1 January 2027

**Mathematical results.** For left and right rotations and a swap of the
first two tiles, [D13](discovery/D13/) and [D15](discovery/D15/) prove
exact one-size transfer tests in [Lean](discovery/Cutoff.lean). For words
of at most d ≥ 3 moves, the smallest sufficient list has 2d+1 distinct
tiles for order alone, d+1 with an optimal one-bit tag per word and d
with the signed count. This is a statement within the defined semantics.
Priority is unestablished.

**Observations.** [D14](discovery/D14/) fit a supplied family of counters
and classified all 4,773,362 larger-size pairs correctly across two
related alphabets. [D16](discovery/D16/) reused 908 substitutions without
recalibration. All 408,240 distances matched. Setup plus search took
763,532 primitive moves compared with 816,483 for cancellation and
758,736 for refitting. The evidence does not establish a time saving
or an improvement to general intelligence.

## When counting stops working · 2 January 2027

[Review of D13–D16](discovery/representation/review.md). The original
proof replayed. Three labelled pairs already force the linear solutions.
D14 held out program bounds, with eight tiles present in training labels.

**Mathematical results.** Start at 2g tiles with at most g+1 moves per
program, exchanging positions 0 and g at every size. [Lean](discovery/representation/proofs/)
checks the exact minimum number of tag values alongside the final order.
It is six at g=2 and four for every g ≥ 3. The latter formula was
constructed after seeing the experimental failures.

**Observations.** [R01](discovery/representation/experiments/R01/) found
a seven-state machine. [R02](discovery/representation/experiments/R02/)
found a six-value arithmetic tag. Both were exact in the four-tile task.
On 2,263,066 dependent follow-up pairs, the machine made 9,006 false
merges and 27,469 false splits. The arithmetic tag made zero false merges
and 158,439 false splits. Neither satisfied the full transfer criterion.

## Reading inherited counters · 2 January 2027

[Protocol](discovery/representation/experiments/R03/protocol.md) ·
[Results and cost](discovery/representation/experiments/R03/) ·
[All fitted rules](discovery/representation/experiments/R03/fit.jsonl) ·
[Transfer data](discovery/representation/experiments/R03/raw.jsonl)

**Observation.** R03 fixed the two R02 registers and supplied the gap g.
It selected two Boolean expressions from pair labels at g=3–5. On the
five tasks g=6–10 the primary rule caught all 765 unsafe pairs and kept
451,181,229 valid matches. The old R02 signs made 62,778,967 false
splits on these same tasks. The comparisons are dependent. Four of 62
tied representatives failed transfer. No claim about runtime savings or
autonomous invention of the counters.

**Mathematical results.** [Readout.exact_tag](discovery/representation/proofs/Readout.lean)
certifies the frozen primary rule for every g ≥ 3 with 2g starting tiles,
at most g+1 moves per word and fixed swap distance g. The existing
four-value lower bound makes the two-bit output optimal under the defined
test. [Context.distinct_context](discovery/representation/proofs/Context.lean)
proves that any exact readout of these fixed registers with a separate
context code must distinguish every even gap ≥ 4 from every larger gap.
Making the output larger cannot make up for a missing size input here.

## Choosing what to count · 2 January 2027

[R04 protocol](discovery/representation/experiments/R04/protocol.md) ·
[Fits and failures](discovery/representation/experiments/R04/fit.jsonl) ·
[Transfer](discovery/representation/experiments/R04/raw.jsonl) ·
[Results, cost and replay](discovery/representation/experiments/R04/)

**Observation.** We supplied the search language and two blank integer
registers. The learner chose updates and a two-bit readout from 22,408
labelled pairs on gaps 3–5. Across all six anonymous namings the guided
order found a fit at pair 14. Of 62,128 register pairs, 20 survived the
consistency filters. Random order found five fits and exhausted its
eight formula searches on seed 20270102. Additive updates failed all six
times. The privileged fixed-register control succeeded every time.

All 17 selected fits, four distinct decoded programs, caught all 966
unsafe matches and kept all 3,407,029,260 valid ones on gaps 6–11.
Gap 11 was new, with 201 unsafe pairs. Every naming also yielded six
incompatible words in the separate four-tile control. These are dependent
comparisons. The search recovered a solution in a deliberately chosen
language on a family we already understood. The six guided searches
took 6.090 seconds, the six random ones 11.227 seconds and the six fixed
ones 5.767 seconds. Generating labels and testing transfer cost extra.
US$0 in external services.

**Mathematical result.** [Anonymity.exact_decoded](discovery/representation/proofs/Anonymity.lean)
covers the guided formula and the alternative found by random search
in both orientations. Starting at 2g with at most g+1 moves per word,
g ≥ 3 and fixed exchange gap g, equal tags on a matching starting order
are equivalent to agreement on every larger ring. The fixed control
is covered by the R03 proof. This establishes exactness of the selected
programs. It gives no guarantee about what search will find on a new task.

**Mathematical result.** [Anonymity.order_required](discovery/representation/proofs/Anonymity.lean)
uses the same four witnesses to show that any safe streaming tag must
respond to the order of X and each rotation on some reachable state.
This excludes purely additive updates with any number of counters
and any final readout. It does not force the particular updates found.

## Diagnosing a failed rule · 2 January 2027

[R05 protocol](discovery/representation/experiments/R05/protocol.md) ·
[Selection](discovery/representation/experiments/R05/fit.jsonl) ·
[Transfer](discovery/representation/experiments/R05/raw.jsonl) ·
[Costs and reproduction](discovery/representation/experiments/R05/)

**Observation.** A learner retained the old rule at g+1 moves and
selected two drift comparisons and a parity test on exchange addresses
when allowed g+2. It eliminated all 509 unsafe merges and 1,839 false
splits on the longer tasks at gaps 6–8. Of 60,265,419 dependent pairs,
10,759 had to separate. A restart in the expanded language selected
the identical rule. Diagnosis saved 210 recursive calls but evaluated
the same features. The original restart found no fit in 62,128 pairs.
We supplied the language. No independent discovery of its primitives
or general speed advantage follows. US$0 in external services.

**Mathematical results.** [Repair.exact_tag](discovery/representation/proofs/Repair.lean)
certifies the selected rule for every g ≥ 3, starting at 2g with fixed
exchange gap g and at most g+2 moves per word. Conditional on a matching
starting order, equal tags are necessary and sufficient for agreement on
every larger ring. The exact minimum number of tag values is
[six at g=3 and five at g=4](discovery/representation/proofs/Small.lean),
then [four for all g ≥ 5](discovery/representation/proofs/Large.lean).
The smaller codes were constructed after the experiment.
[Eight pairs](discovery/representation/proofs/AffineLimit.lean)
exclude any two independent integer registers with token-specific slopes
in {−1,0,1}, even allowing arbitrary offsets, starting values and readout.

## Memory limits after R05 · 2 January 2027

**Mathematical results, derived after scoring.** [Online.exact_tag](discovery/representation/proofs/Online.lean)
computes an optimal-size tag in one pass for g ≥ 3 at length ≤ g+2.
It retains at most two exchange addresses for g ≥ 5, or six for the two
smaller gaps. [Runnable checker](discovery/representation/online.py).
The number of bits per address still depends on g. The starting-order
comparison is separate. This construction was derived from the proof.
The learned test in the frozen experiment used two passes.

[MemoryLimit.even_gap](discovery/representation/proofs/MemoryLimit.lean)
proves the original R04 counter collision at every even gap from four,
with g+2 moves. In a distinct setting, with g+4 moves and a gap divisible
by four, `MemoryLimit.arbitrary_family` proves that adding any number of
independent registers with letter-specific updates x ← m x + c,
m in {−1,0,1}, cannot yield a safe tag. The two programs match at 2g
and disagree at 2g+1. No additional scoring or external spend.

## A cheaper reference for the next move · 2 January 2027

**Mathematical result.** [LocalGate](discovery/representation/proofs/LocalGate.md)
covers one fixed sequence of swaps on positions 0 through g as a
single instruction, alongside L and R. With g ≥ 1 and at most g+2
instructions per word, equality on all sizes above 2g is equivalent to
equality at 3g+4 alone, or jointly at 2g+2 and 2g+3. It is also equivalent
to comparing [displacement and the permutation on the integer line](discovery/representation/local_gate.py).
These tests need no starting order. At length 2g+4,
[one pair for each g ≥ 2](discovery/representation/proofs/Boundary.lean)
matches on the line, at 2g and from 2g+2 onwards but fails at 2g+1.

**Verification on existing data.** The [R05 replay](discovery/representation/experiments/R05/check.py)
compared the three methods with full future traces for 176,898 word entries
across twelve overlapping tasks. All three gave the same partitions.
The held-out challenge used 1,486,050 future simulations. Testing only the
last size would take 127,938. No new timing comparison was run. This
weakens any speed inference from the old baseline. The proposed three-cycle
has a verified move definition and horizon. No R06 training or scoring.

## E025 budget check · 2 January 2027

**Observation at a187081.** The [verification and replay](reviews/2027-01-02/)
found that Search 1000 gets 13,920 fewer solver tests per line than Search 10.
Look 300 gets 17,920 above the target. The first and third predictions have
matched counts. This audit makes no claim about the outcome of any prediction.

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

**E025 verification update.** Recomputing the published table from
[raw scores](E025/raw/) reproduced [score.txt](E025/score.txt) byte for
byte. The [budget audit](reviews/2027-01-02/) still applies. The second
prediction compares unequal practice counts. The solver versus Look 10
comparison had matched counts. No claim of sustained RSI follows.
