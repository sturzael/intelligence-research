# What should we still test?

## Update · 2 January 2027 · Are our self-improvement results new?

**No. Most were already published, some almost exactly.** AI agents searched from eight angles, and two more reopened the papers to check what was claimed. Most papers were read in part, and many are unreviewed preprints only days or weeks old.

| What we found | Who got there first | How much was read |
|---|---|---|
| A better solver is not a better improver ([E022](E022/README.md)) | [Simulated organisms, 2008](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1000187). [Nearly our toy, 2021](https://arxiv.org/abs/2103.06435). [Neural networks, 2021](https://arxiv.org/abs/2109.13800). | Most of the first two. Parts of the third. |
| Judge an improver by what its descendants reach ([E023](E023/README.md)) | [STOP, 2023](https://arxiv.org/abs/2310.02304), one step ahead. [GESMR, 2022](https://arxiv.org/abs/2204.04817), 100 ahead. [Huxley-Gödel Machine, 2025](https://arxiv.org/abs/2510.21614), and several in 2026. | Main sections |
| Test an improver by moving only the improver to a fresh start | [STOP](https://arxiv.org/abs/2310.02304), then [Hyperagents, 2026](https://arxiv.org/abs/2603.19461). An [audit of 114 studies](https://arxiv.org/abs/2610.27610) found that 4 of 26 claims of a better improver did it on a matched budget. | Main sections |
| A one-sentence rule gets agents to test a false note ([E020](E020/README.md), since corrected) | [Noted, Not Checked](https://arxiv.org/abs/2612.43858), 27 December 2026: a false note, four agents in a row, doubt wording and a one-sentence rule. For one handover, [stale constraints](https://arxiv.org/abs/2608.25553). | Main text |
| Rewritten notes lose their evidence ([E021](https://github.com/sturzael/intelligence-research/blob/claude/e021-improver-handbooks/E021/README.md)) | [Useful Memories Become Faulty, 2026](https://arxiv.org/abs/2605.12978) | Parts |
| How far ahead to judge an improver ([E025](E025/README.md)) | [Evolution strategies with an inner and an outer loop](https://gwern.net/doc/reinforcement-learning/model-free/2002-beyer.pdf), section 4.3.2, which traces them to 1978 to 1994. [Choosing the length of the inner loop, 2009](https://doi.org/10.1145/1569901.1569970). [The Time Value of Evolution, 2026](https://arxiv.org/abs/2608.13297). | That section, two abstracts and parts of the 2026 paper |
| How many machines to check ([E027](E027/README.md)) | [Cutoff Bounds for Consensus Algorithms, 2017](https://link.springer.com/chapter/10.1007/978-3-319-63390-9_12): 2d + 1 machines are enough, and d + 1 is named as a suspicion. [A 2020 paper](https://arxiv.org/abs/2004.09621): its main theorem gives d + 1 for the algorithms that fit both languages. | Parts |
| How long you must watch a loop ([E024](E024/README.md)) | [Moore, 1956](https://doi.org/10.1515/9781400882618-006). [Pighizzini and Shallit, 2002](https://doi.org/10.1142/s012905410200100x), restated in [a 2011 paper](https://arxiv.org/abs/1103.1622). | The 1956 and 2011 theorems. Not the 2002 paper. |

**Our common question already has names.** "When does a finite check settle it forever?" is called a [*completeness threshold*](https://people.mpi-sws.org/~joel/publications/lct12.pdf) or a *cutoff* in program checking, and [*length complexity*](https://arxiv.org/abs/2506.03085) in learning theory.

**Do real AI agents get better at improving? Nobody has settled it.**
- **Yes:** [STOP](https://arxiv.org/abs/2310.02304), [Hyperagents](https://arxiv.org/abs/2603.19461), [FreeEvolve](https://arxiv.org/abs/2610.09197) (+6.9 points on fresh agents), [MetaRSI](https://arxiv.org/abs/2609.06396) and [Looped-RSI](https://arxiv.org/abs/2612.47265) (29 December, abstract only).
- **Not reliably:** [Waiting for Gödel](https://arxiv.org/abs/2612.06167) in five models, [Improving the Improver](https://arxiv.org/abs/2612.14010), where gains came and went without adding up, and a [matched-budget test](https://arxiv.org/abs/2612.04773) where an improver that rewrote itself beat a fixed one by 0.003.
- **Mixed:** an [audit of Hyperagents](https://arxiv.org/abs/2612.16674) found the evolved improver fixed more and still broke too much.

**What we did not find.** A search cannot show that something is new.
1. The main ways of choosing improvers compared with simply passing on the trained solver, all at equal work and all judged on unfamiliar problems. [E025](E025/README.md) does this in a small world made of real theorems. In image recognition, handing down what was learned was already known to do most of the work ([2019](https://arxiv.org/abs/1909.09157), [2020](https://arxiv.org/abs/2003.11539)).
2. Whether a library that Lean has checked makes later AI agents better at *extending* a library in an unfamiliar subject. The closest study, [CircuitProver](https://arxiv.org/abs/2607.27259), scored solving: checked lemmas made later proofs shorter and quicker to find.
3. What "try it once" costs over several handovers when a limit is real.

The December update follows.

---

## Update · 23 December 2026 · Is the correction question still open?

We asked whether knowledge that is easy to pass on is also hard to correct. **The broad version has been answered. A narrower one looks open.**

| Work | What it already covers | How much we read |
|---|---|---|
| [When Stale Constraints Go Unchecked](https://arxiv.org/abs/2608.25553) | Agents rarely re-check an inherited constraint that reads as settled. About three in four decisions followed it after it was withdrawn. A one-sentence rule about what to check first recovered most of the loss in one setup. | Abstract, introduction |
| [The Memory Trust Gap](https://arxiv.org/abs/2609.01852) | Wording, recency, authority and position change how much models trust a stale note, and the effects shift with model size. | Abstract, introduction, conclusion |
| [STALE](https://arxiv.org/abs/2605.06527) | Models can retrieve updated evidence and still fail to act on it. | Abstract |
| [EvoBelief](https://arxiv.org/abs/2610.12789) | An agent can store beliefs as testable hypotheses, link them to evidence and retire them after counterexamples. | Abstract |
| [Agents Cannot Hand Over What They Have Not Yet Understood](https://arxiv.org/abs/2611.18642) | Short notes passed down a chain lose knowledge. Rewriting from the original record recovers much of it. | Abstract |
| [Environmental variability shapes cultural learning](https://doi.org/10.1073/pnas.2505283122) | In people, procedures are cheap to pass on but inflexible. Goals and causes are more flexible and cost more to use. | Abstract |
| [The double-edged sword of pedagogy](https://doi.org/10.1098/rspb.2026.0619) | In people, inheriting a heuristic led to broader exploration than inheriting a solution. | Abstract |

**What we should not claim:** that stale notes mislead agents, that wording matters, or that procedures are less flexible than reasons.

**What we did not find:** a comparison of note formats, at equal length, that scores the benefit when a note is true and the harm when it is false, then follows both down a chain of handovers. This was a targeted search of recent papers. It does not establish that the question is new. A deeper search comes before any run.

The [current plan](PLAN.md) uses this narrower question. The 22 December review follows.

---

22 December 2026 · Targeted literature review · Proposals only

**Can a community teach its successors how to find the exceptions to its own best ideas?**

A farming community passes on a rule that works every season. The founders disappear. In some new worlds a change in soil makes the rule dangerous. In others it still works. Checking every field costs more than the harvest. What should the founders leave behind?

Our strongest candidate is a method for designing a cheap test when the original evidence no longer applies. The strongest competing explanation is that a few good examples, or an ordinary experimental design algorithm, do just as well. We should give both a fair chance.

## What the literature changes

These are decisions about our programme. The findings below are specific to the tasks studied. Links include conference papers, journal articles and arXiv manuscripts. This pass used abstracts and selected paper excerpts alongside the [earlier RSI review](notes/RSI-PROGRAMME.md). It cannot establish priority.

| Our idea | Closest evidence | Decision |
|---|---|---|
| Native speakers | [Lowe et al.](https://ifaamas.org/Proceedings/aamas2019/pdfs/p693.pdf) separate sending informative signals from actually influencing a listener. [Drawing with Strangers](https://arxiv.org/abs/2606.10582) reports mutual understanding between independently trained groups through visual resemblance. | Keep message interventions as a check. Remove shared visual cues before attributing transfer to an invented convention. |
| Two islands | [Unsupervised Translation of Emergent Communication](https://arxiv.org/abs/2502.07552) translates emergent languages without paired examples. | Replace simple translation with a test where old words still translate but the facts behind them change. |
| Artificial childhood | [Human Adults and LLMs as Scientists](https://arxiv.org/abs/2606.06464) compares active human explorers with observers of the same trials and evaluates LLM exploration. [Deep Adaptive Design](https://proceedings.mlr.press/v139/foster21a.html) trains a policy to choose informative experiments. | Keep replay as a control. Test whether the explorer can teach someone else to choose informative trials in a different world. |
| The last founder | [Few-shot imitation](https://www.nature.com/articles/s41467-023-42875-2) demonstrates cultural transmission. [Artificial Generational Intelligence](https://arxiv.org/abs/2406.00392) reports accumulation through context and weights. [Emergent Social Learning](https://proceedings.mlr.press/v139/ndousse21a) shows training conditions matter. | Drop the broad existence question. Measure how much inherited knowledge helps and hurts after a hidden change. |
| The confident majority | [Copies or Sources?](https://arxiv.org/abs/2610.06192) holds evidence fixed while varying repetition. Referring back to readings sharply reduced premature decisions. | Retire the original as a novelty claim. Use explicit source references as a cheap baseline. |
| The retired expert | [Trust Between AI Agents](https://arxiv.org/abs/2606.14923) studies trust, failure and recovery. [STALE](https://arxiv.org/abs/2605.06527) tests whether changed facts invalidate related memories. | Merge with the founder test. Hide the change and charge for finding out. Include worlds where suspicion wastes resources. |
| The telescope | [q-devBench](https://arxiv.org/abs/2610.41717) studies measurement and analysis with instruments. | Separate operating an instrument from inventing a useful measurement. Compare with an existing instrument and a trained experiment selector. |
| E019 | [Is This LLM Library Learning?](https://aclanthology.org/2026.eacl-long.163/) found that gains in three systems often vanished or reversed after accounting for compute. | Make full cost accounting standard. Keep the break-even question for environments where old tools become misleading. |
| SR-S and Sight against skill | [Metaⁿ](https://arxiv.org/abs/2608.24735) reports gains from recursive layers. [RSI4S-Bench](https://arxiv.org/abs/2612.10785) reports no net gain from self-modification over the preceding level and transfer gains in 22 of 42 comparisons. These evaluate different systems and outcomes. | Use fresh starting systems and separately score how efficiently successors improve them. A higher final score alone cannot answer that. |
| Blindness ratchet, model handover and Inherited suspicion | [Failure transfer experiments](https://arxiv.org/abs/2610.22984) found repair easier than generalisation, with successful trajectories improving transfer. The [previous review](notes/RSI-PROGRAMME.md) covers blind spots and harness tampering. | Keep an independent record of missed events. Compare an inherited investigation method against successful examples, including their full sequence of actions. |

## First choice · Teach me when you're wrong

**Prediction.** A successor given a way to design tests will lose fewer harvests after an unfamiliar change than one given the founders' best examples. The advantage must pay for the extra tests in unchanged worlds too.

1. **Build a world with competing explanations.** In training, wet fields are also shaded. Both moisture and shade predict the harvest. A controlled trial can separate them. Reserve fresh combinations, different variables and different causal rules for evaluation.
2. **Check what can be known.** Include worlds where no affordable action distinguishes the explanations. Above-chance identification there would suggest leakage. Confirm that a designer who knows the possible rules can distinguish them in the solvable worlds.
3. **Replace every founder.** Give identical fresh learners either nothing, a rule, successful demonstrations, a fixed checklist or a procedure for choosing the next test. Match storage, feedback and total budget. Include a simple strategy that picks the trial on which remaining explanations disagree most. Give it the same information about possible rules as its competitors.
4. **Change two things independently.** Keep or change the underlying rule. Keep or rename the observable symbols. Include all four combinations. This separates misunderstanding a message from trusting an obsolete fact. Give all groups the same small set of examples for interpreting renamed symbols.
5. **Score independently.** Measure lost harvest relative to an informed farmer, plus the cost of tests in harvest units. Report changed and stable worlds separately, with cost curves across change frequencies. Also record first informative trial, false alarms, training compute, handover cost and total compute. Use paired worlds, independently trained groups and uncertainty across worlds.
6. **Try to disprove it.** Shuffle the inherited procedure between unrelated worlds. Compare it with the best fixed checklist and disagreement strategy selected on development worlds. If the simpler strategy matches it, keep the simpler strategy. If it works only with familiar labels, narrow the claim to communication. If it works only after a change, report the change frequency needed to break even.

Start with scripted policies to check that the test can discriminate. A scripted advantage only establishes that the environment rewards that strategy. To study emergence, let initially untrained agents choose what to transmit under a fixed budget, with no instruction to invent checks. Repeat with a different architecture and an unrelated world before generalising. Freeze sample sizes, cost weights, practical effect threshold and exclusions before scoring.

## Two further bets

**Can a language make a community harder to correct?** Teach separate groups using a compact name for each rule, a description of the observations, or an invented code. Equalise message budgets. Select groups with comparable initial understanding on development worlds. After a hidden change, measure how many contrary observations it takes to revise the rule. If a shared label speeds teaching but delays correction, measure where that trade changes sign. If the delay disappears when evidence is equally accessible, the bottleneck may be memory access.

**Can an instrument outlive its inventor?** Let a learner combine simple actions into a measurement, such as comparing two plots that differ in only one property. Hand a newcomer either the reading, the instrument or its construction method. Change which property matters and remove the old instrument. Can the newcomer build a different useful measurement more cheaply than a fresh learner using the same parts? Charge for every failed construction. Reject devices that merely reveal a hidden answer through the simulator.

## What would count as recursive improvement?

One successful handover shows transfer. Only after that works should we compare successive generations as teachers. Give each generation the same fresh learners and equal budgets to develop their own successors. Evaluate those successors on unseen worlds against fixed teaching rules, random edits and a growing archive. Ask whether later teachers repeatedly produce better teachers after all costs. A single jump or an advantage confined to one architecture limits the conclusion.

[Ideas](IDEAS.md) · [Research questions](QUESTIONS.md) · [Original experiments](How-Does-Intelligence-Improve.md)
