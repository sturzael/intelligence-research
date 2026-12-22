# Research questions

[Current plan](PLAN.md) · [How we work](METHODOLOGY.md)

[22 December literature review and revised priorities](LITERATURE-REVIEW.md)

**What are the minimum conditions for intelligence to emerge, accumulate and correct itself, whatever it is built from?**

That is the long-range question. The [current plan](PLAN.md) works on one part of it: **how can a learner correct what it inherits?**

A model can do well at one of these and fail at the others. We can test each separately.

| Question | What would convince us? | What could fool us? |
|---|---|---|
| How does a useful behaviour emerge? | Learners trained from scratch develop it repeatedly. Removing the proposed cause reduces it on new tasks. | A pretrained model already knows the behaviour, or the reward explicitly demands it. |
| **Can a learner correct what it inherits?** (current focus) | The same note helps when it is true and is dropped when it is false, at a fair cost, on tasks nobody tuned for. | The learner simply ignores notes, or a one-line reminder to check does just as well. |
| What carries knowledge between learners? | A fresh learner uses a lesson on an unfamiliar problem after the teacher leaves. | A familiar partner can decode the message, or the answer was in the notes. |
| Does discovery get cheaper over generations? | Later generations reach the same standard on fresh, equally difficult problems at lower total cost. | Easier tasks, hidden teaching costs or a single early improvement. |
| Does the ability to improve itself improve? | Given identical fresh starting systems and budgets, later improvers repeatedly produce better successors than earlier ones and fixed alternatives. | A stronger starting solver or a larger inherited library. |

## How far can we generalise?

- **One model.** Record the model, training history, prompt and environment. A behaviour seen here describes this setup.
- **One learning mechanism.** Change one condition at a time. Use independently initialised learners, repeat across worlds and count the total cost of training, exploration, communication and tools.
- **Across architectures.** Repeat the comparison with different model families and unfamiliar tasks. Report where the effect disappears or reverses. A result shared by the tested systems still leaves other architectures open.

To ask whether a condition is necessary, remove it and give the learner a fair alternative. If the behaviour still emerges, we have a counterexample to necessity. If it disappears, we have a dependency in that setup.

[Ideas and comparisons](IDEAS.md) · [Full report](How-Does-Intelligence-Improve.md) · [Evidence](EVIDENCE.md)

## Earlier questions and decisions

The original IDs below keep earlier results traceable. Q03 and Q16 were priorities after the withdrawal pilot. E016 tested classifier selection. E017 and E018 survive as summaries in section 7 of the report.

**Q01. Can one learner pass on a lesson that makes a replacement learn its next task more cheaply, once the message is gone?** E014-P measured immediate decoding. E014-Q1 shows why beating a fresh learner alone is insufficient. The [withdrawal pilot](E015/README.md) failed its screen.

## Questions that could change the research direction

| ID | Question | Evidence that would justify pursuing it |
|---|---|---|
| Q02 | Does the total cost per newly mastered skill keep falling as prior skills accumulate? | Predict performance at unseen task counts better than a one-time speedup plus a fixed cost per skill. Charge for retaining old skills. |
| Q03 | Can an AI research process increase independently verified discoveries per hour over successive rounds? | On blind tasks, inherited methods beat a fresh start and a searchable notebook at matched total cost. Count failed attempts and verification. |
| Q04 | Can independently trained networks invent questions that make their answers portable? | Receiver-chosen references beat fixed references, active sampling and compressed examples after charging both directions of communication. |
| Q05 | Can a model grow without invalidating what other models taught it? | A genuinely expanded network retains old messages and learns new skills more cheaply than retraining or translating them. The wider E014 recipient was trained separately. |
| Q06 | Can a learned update rule carry across architectures and task families? | The rule beats tuned standard optimisers on unseen families after including the cost of discovering it. |
| Q07 | Can new representations change the slope of the learning curve? | A fitted change of slope predicts untouched scales outside the fitting range and survives simple representation-transfer controls. |
| Q08 | Can smaller specialists share skills more economically than one large learner? | Higher verified accuracy at matched total training, inference, communication and coordination cost. |
| Q09 | Can synthetic rehearsal reveal errors the learner would otherwise preserve? | More externally verified exceptions found than replay, with no increase in false discoveries. |
| Q10 | Does pruning duplicated concepts help a learner recognise unseen problems? | Compare a fixed memory budget with random pruning, recency, deduplication and a simple lookup index. Measure lost exceptions and provenance. |
| Q11 | Can a learner tell when to distrust its own history? | Detect subtle changes on unseen domains at a prespecified false-alarm rate. Then score whether it chooses the right replacement. E011-F is the warning. |
| Q12 | Can future learning be predicted from ordinary performance? | A diagnostic beats simple learning curves, uncertainty and a few new labels on held-out families. Keep closed until a new observable is proposed. |
| Q13 | Does experience affect which contradictions get investigated? | A difference survives equal search budgets, matched feature scaling and explicit controls for sampling and stopping. E002, E003, E010 and E013-D explain much of the earlier signal. |
| Q14 | When does forgetting help discovery? | A learner selectively forgetting stale rules recovers faster under change and retains useful rules when the old environment returns. |
| Q15 | Can an apparent plateau conceal a different internal algorithm? | Equal training scores diverge on structural extrapolation and matched interventions identify the cause. WR-003 accuracy alone cannot answer this. |
| Q16 | Can an agent improve which research questions it selects? | Blind external grading of hypotheses selected before results, against random, literature-only and expert-curated candidate queues. Separate question selection from execution skill. |

## Reading map

These are starting points from prior reviews. None is evidence that the proposed experiments are novel.

- Q01–03 and Q07 · [Linear representation transfer](https://proceedings.mlr.press/v139/tripuraneni21a.html), [sequential multitask learning](https://openreview.net/pdf?id=Bygi-YNNC4), [Anthropic on agent scaling](https://assets.claude.com/0cc541ea7ca88ae952caee54060fba473d45947d.pdf). Measure verified output separately from agent activity.
- Q04–08 · [Relative representations](https://arxiv.org/abs/2209.15430), [federated distillation](https://arxiv.org/abs/2012.00632), [staged training](https://proceedings.mlr.press/v162/shen22f.html), [DiscoRL](https://www.nature.com/articles/s41586-025-09761-x), [latent communication benchmarks](https://arxiv.org/abs/2612.03355).
- Q09–16 · [Sleep](https://arxiv.org/abs/2606.03979), [DreamCoder](https://arxiv.org/abs/2006.08381), [underspecification](https://jmlr.org/papers/volume23/20-1335/20-1335.pdf), [algorithm selection](https://arxiv.org/abs/1111.2249), [predicting plasticity](https://arxiv.org/abs/2605.09044).
