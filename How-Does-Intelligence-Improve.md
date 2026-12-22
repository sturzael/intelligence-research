# How does intelligence improve?

Wild Interactive · Independent research notes · 14–21 December 2026

**If an AI spends a year solving problems, what should it be able to do on day 366 that it couldn't do on day one?**

It might recognise a familiar problem. It might learn an unfamiliar one faster. It might even have worked out a better way to investigate problems, so that another model could take over and keep improving.

We've seen evidence of the first two in small experiments. The third is still open.

## The result that changed the question

Imagine teaching a network a rule, then showing it an example that contradicts what it learnt. A fresh network takes 41 steps to become confident in the right answer. The experienced network takes 24.

That sounds like a saving of 17 steps. It is, if the first lesson has already been paid for. The experienced network spent **1,000 updates** on that lesson.

**A later check changed how we read this.** We took a fresh network with no experience and scaled its random starting weights up to the experienced network's size. It needed 23 steps. Bigger weights alone are enough to produce the saving, so we can't yet credit it to what the network learned. ([Review, 22 December](reviews/2026-12-22/README.md))

The questions it raised still stand. Would it save another 17 steps on the next problem? Would the saving grow? What if the next problem required it to abandon the rule entirely?

Those questions connect nearly everything we tried.

## 1. What happens when the rules change?

### Can an AI learn when to distrust its past? · WR-001 and WR-002

We gave small networks a sequence of examples and asked them to infer a rule. Sometimes the earlier examples followed a different rule from the recent ones.

The first task was too hard. The networks were guessing, so we couldn't tell whether past experience was interfering. We simplified the task until the networks could reliably learn it.

Then we changed how often the rule switched during training. With four recent examples and conflicting older evidence, accuracy rose from **65.7% to 78.8%** when just 5% of training sequences included a switch. Accuracy when the history agreed stayed around 94–95%.

A little experience of being wrong helped the network respond to change. Making the rule change every time produced much less consistent results. We saw this in one small family of rules with three training seeds.

### Can a network memorise everything and still miss the rule? · WR-003

We taught networks addition on a clock with 31 positions. Every network eventually answered every training question correctly, even one trained on shuffled answers.

For the widest network, accuracy on unseen sums was **12.5%** after training on 40% of possible pairs and **96.0%** after training on 70%. Removing certain repeating patterns in its weights damaged its answers. Those edits also removed more weight than the comparison edits, so we couldn't tell how much the particular patterns mattered.

The perfect training scores hid a vast difference in what the networks could do next. The larger training set was a follow-up choice, and the two conditions had different test sets.

## 2. Can an AI know something and still fail to notice it?

### Does previous success make a mistake harder to correct? · E001 and E001-H

We gave a network examples where a shortcut and the real rule always agreed. After 1,000 updates, it assigned 99.9% confidence to the right answers on familiar examples. In the stronger shortcut setting, it assigned just 3% to the right answers when the shortcut broke.

Yet, once we supplied the missing evidence, the experienced network often corrected itself faster. That's the 41 versus 24 result from the opening. We reproduced all 2,048 rows across four conditions and 512 paired starting points. We measured steps to 90% confidence. The first correct guess could come earlier.

**A learner can be confidently wrong and still be quick to learn once someone shows it what it missed.** The [later check](reviews/2026-12-22/README.md) suggests larger weights may explain the speed. That made us wonder who would find the missing evidence.

### Would it choose the right evidence for itself? · E002, E003, E004 and E005

We let the network choose which example to inspect. Some choices would distinguish the real rule from a shortcut. Others looked uncertain but taught it very little.

With distracting examples present, the main comparison was inconclusive. Then we changed how the system accounted for the size of each input. In one deliberately constructed case, the rate of choosing useful evidence jumped from **17.3% to 100%**. Input size was irrelevant to the correct answer in this task.

That gave us a simpler explanation for the failure. The method for ranking evidence could create the blind spot. We retired the broad claim in E004 and deferred E005, which asked whether repeated success alone changes what a learner investigates.

### Could the missing knowledge still be there? · E007-D, L and Q

After learning a second rule, networks in one run still contained enough information for a separate test to recover the earlier rule about 99% of the time. Yet their chances of independently finding conflicting evidence in four attempts fell from **95.3% to 51.6%**.

In a follow-up, changing how we read the network's internal signals improved discovery by 35.2 percentage points. The alternative reader received extra guidance, which limits the conclusion.

This is the distinction we'd most like to carry forward. If a system overlooks something, check what it was able to see, what it chose to inspect and what it did once the evidence arrived.

## 3. Can we predict which learner will improve fastest?

### Can we tell by looking inside the network? · E006-K, W and D1

A mathematical approximation predicted that experience would save almost eight steps when a familiar rule was reversed. The real networks took about **50 extra steps**. When the original rule stayed valid, experience helped.

Increasing network width reduced much of the prediction error. In a separate test, signals that helped predict the very next update lost their advantage over 20 updates. The answer depended on the architecture, the next task and how far ahead we looked.

### Does more varied experience produce a more adaptable learner? · E008-T through T6

We compared learners with similar current scores but different histories. Measurements of their internal state gave little warning about which would learn an unfamiliar task faster. A few labelled examples helped on some tasks. An early test also gave the networks a task their design made unusually difficult.

We tightened the comparison and tested two opposite versions of the same rule. The remaining benefit of varied experience was **0.92 percentage points**. Only 90 of 128 pairs met our matching criteria.

We stopped pursuing the broad claim that more variety reliably improves future learning. The small remaining difference applies to that selected group.

### Does a slow start mean a learner has hit its limit? · E012-B through E2

One apparent learning failure came from a restriction in the network's design. Once we removed it, the experienced networks ended with 10.2% lower error after 600 updates.

In a separate test, **75 of 80** runs on one family of curved relationships eventually succeeded despite showing no early improvement.

A flat early learning curve was a poor reason to abandon those runs. In a later test, waiting until step 600 cut ranking errors by 22.6 percentage points, though the rankings still missed some eventual winners.

## 4. When should a system change its mind?

### Does it matter when evidence was collected? · E009 and E009-B

Two histories can contain the same number of successes and failures. In one, the failures happened years ago. In the other, they all happened this week.

Across 4,096 paired histories, losing the timing information hurt predictions when the underlying rule could change. In the stable control, the penalty disappeared. Ordinary statistical updating explained the pattern.

A practical implication is that a memory system should preserve enough history to tell whether a once-reliable fact has gone stale.

### Is a good-enough answer harder to abandon than an obviously bad one? · E010 through E010-C

We reviewed whether saved evidence could answer questions the learner had never considered. We then tested whether an acceptable familiar answer caused it to stop searching too early.

Across 20,000 paired search problems, the predicted disadvantage grew by 1.35 percentage points in one environment and shrank by 0.74 in another. When every search continued for all eight attempts, the difference between acceptable and failing answers disappeared.

The order of the search and the decision to stop explained what we saw.

### Can the system recognise when its history has become unreliable? · E011 and E011-F

The first method missed about two-thirds of abrupt changes. A follow-up detected 88.9% of abrupt changes, but missed 61.9% of subtle ones and raised false alarms 14% of the time.

We also tried three small thought experiments using computer-generated choices.

- **Predicting preferences.** Six comparisons exposed a complete ranking. Predictions fell from 100% to 25% when we rotated that ranking.
- **Repairing preferences.** One check repaired the exact change we had designed it for. The same repair scored zero when the entire order reversed.
- **Choosing what to check.** Two search strategies both found 25% of changes overall. One found half the changes in rarely rehearsed situations and none in familiar situations. Its own sampling rule created that split.

These examples show why an average can conceal a blind spot. Detecting that something changed also leaves a second question open. What should replace the old belief?

## 5. Does a bigger memory make a better learner?

### What happens when a system keeps old explanations? · E013-A through D

Keeping two possible explanations helped when the environment changed. Ordinary probability updating explained the improvement.

We then gave a solver a library of familiar shortcuts. Across 9,000 symbolic problems, discovery on unrelated tasks fell by 6.33 percentage points. On review, we found we'd selected those tasks to exclude precisely the shortcuts the library favoured. Given enough time, the solver found every answer. Our test had built in the conflict.

In a follow-up using handwritten digits, replaying old examples preserved much more of an earlier skill. Choosing which memories to consolidate added only **0.23 percentage points** over ordinary replay. The uncertainty range included both a loss and a gain, and the memory budgets differed.

Remembering old examples helped in this setting. We found little reason to prefer the more complicated selection method.

## 6. Can one AI teach another in a language of its own?

### Can a new network read an old message? · E014-P

Imagine two networks that have never trained on handwritten threes or sevens. We show one of them eight examples of each. It can send the other network a single eight-byte message. Can the receiver now tell a three from a seven?

We repeated this across all 45 digit pairs and five random starting points.

| Who received the message? | Accuracy |
|---|---:|
| The network that helped invent the code | 84.4% |
| An independently trained replacement | 50.3% |
| The replacement after calibration on shared examples | 84.2% |
| A wider replacement after calibration | 83.9% |
| A classifier using a fixed mathematical image code | 93.2% |

The replacement recovered nearly all the original performance once it had a way to interpret the message. A simpler code still won.

We then gave the receiver a blurrier view. Instead of learning a private code, the sender answered a series of questions about images both sides already knew. Does this reference image look more like the first group or the second?

**Thirty-two yes-or-no answers scored 84.7%. The learned 64-bit message scored 78.9%.** The shared images and calibration had their own costs. This follow-up reused the same test panel.

### Does more experience quietly damage future learning? · E014-Q1 and Q2-M

Experienced networks reached 94.3% versus 91.3% for fresh ones. A conventional statistical classifier reached 96.9%. In a follow-up comparing similar starting performance, the difference after 50 updates was just −0.11 percentage points across 17 matched pairs.

We found no convincing evidence of hidden deterioration in this setting.

### What remains when we take the message away? · E014-N and E015-A

We gave a learner a lesson, removed the teacher and message, then asked it to learn a new distinction. The test covered 24 paired starting points and six digit pairs.

| Learner | Average labelled examples per class to reach 85% accuracy |
|---|---:|
| Simple classifier using the pixels directly | 2.19 |
| Existing network with no additional lesson | 2.74 |
| Network taught using the teacher's probabilities | 2.97 |
| Network taught using our comparisons | 3.10 |

The task was easy enough that most runs passed at the first opportunity. We checked 95% and 97% too. The simple classifier still led. The difference between our lesson and no lesson was less certain.

We closed this particular teaching approach. We had shown that a message could help with the task it described. We hadn't shown that it made the recipient a better learner afterwards.

## 7. Can experience make research itself faster?

### Can we skip experiments that usually fail? · E016

We fitted eight methods on five datasets, then simulated how different researchers might choose which methods to try. A choice counted as successful if it came within two percentage points of the best available score on unseen data.

A fixed order succeeded in **260 of 500** decisions. Using earlier failures to rule out methods succeeded in **253 of 500** and took nine more attempts overall.

When we removed early stopping, eliminating methods saved 11.5% of attempts compared with trying everything. It also ruled out every best method in 15 cases. The 500 decisions reused 100 data splits across five datasets. They were a way of comparing strategies, not 500 independent discoveries.

The gap between 260 and 253 is within the noise. Resampling the 20 seeds puts it anywhere from 4 fewer to 20 more successes. This test found no benefit from ruling methods out, but it doesn't show that a fixed order is better. ([Review, 22 December](reviews/2026-12-22/README.md))

### Should we test more ideas or check promising ones twice? · E017

Across 40 paired cases on four datasets, repeated checks beat broad exploration by ten percentage points. Against a simple fixed shortlist, the advantage shrank to **one additional success in 40 cases**.

That result made the shortlist the comparison to beat.

### Can the system work out which results need checking? · E018

We tried directing extra checks towards uncertain results. It succeeded in **30 of 48** cases. Splitting the checks evenly succeeded in **31**.

The more complicated method missed the exact winner one fewer time. Neither measure gave us a compelling reason to prefer it. These studies measured how well a system picked classifiers. We still haven't measured whether it makes scientific discoveries faster.

## 8. Where might improvement live?

**The following ideas are proposals. We haven't run them.**

### When does a reusable idea pay for itself? · E019

Suppose a solver spends an afternoon inventing a shortcut. Over the next month it saves ten minutes on each familiar problem, but wastes time trying that shortcut on unrelated ones.

Compare starting fresh, retrieving earlier answers, using newly learnt shortcuts and using a standard library. Count the cost of creating, checking, finding and maintaining each shortcut. Change the problem family halfway through. Does the advantage grow, level off or disappear?

### Can a better solver also become a better improver? · SR-S

Give a small solver a search strategy and a library of reusable operations. Let it propose bounded changes to both. An external checker decides whether each solution is correct.

The revealing comparison is to give the original and revised systems **the same fresh solver** and the same time to improve it. If the later system consistently leaves behind a better successor, we'd have a reason to investigate further. Compare it with a fixed strategy that can accumulate tools and with random edits.

### Can a replacement model inherit the ability to notice what went missing?

A studio receives a request for a report. A second message changes the deadline. A duplicate filter drops that message. Every job the system recorded succeeds. The studio still misses the deadline.

Can the system discover the omission on its own? Can it leave behind a way for the next model to catch a different omission, such as a changed owner?

Keep a separate record of every incoming event. Swap the models, remove the original examples and compare the inherited checks with simple random audits. Count missed obligations, unnecessary work and time to discover a new kind of failure.

This brings us back to the first experiment. **Who finds the evidence that tells the learner it's wrong?** If an improvement survives the original example, the original task and the original model, we have a much stronger reason to believe something useful has accumulated.

## How much confidence should we have?

We have evidence that experience can change what a system notices, how quickly it corrects itself and how well it uses another system's work. **We haven't demonstrated a new scaling law, a compute multiplier or sustained recursive self-improvement.** This report makes no claim of scientific priority.

The experiment names are there so the work can be traced. Related variants are grouped by question. Early conceptual notes reused some experiment numbers. E001-H is counted once, and E014-N is the question tested in part by E015-A.

- **Recovered code and results** cover WR-001–003, E001–003, E001-H, E014-P, E015-A and E016. Earlier checks reproduced the E001-H table, five E014-P cases and the non-timing results of E015-A.
- **Earlier research notes** supply the remaining intermediate findings, including E017 and E018. Some original files are missing. These findings carry less weight until they can be independently checked.
- **Ideas on paper** include E019, the self-rewriting solver and the model handover experiment. No experiment was launched for this report.

[Research archive](README.md) · [E016 experiment record](E016/README.md) · [Where does improvement live?](notes/Where-Does-Improvement-Live.md)
