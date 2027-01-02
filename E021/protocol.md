# E021: Does the improver improve?

**Locked 2 January 2027, before the scored run.** Approved by Elliot Sturzaker on 2 January 2027 with a US$12 stop at list prices, pilots included.

## The idea
Recursive self-improvement needs more than getting better at a task. The thing doing the improving has to get better *at improving*. An inherited handbook can raise scores just by passing on facts, which looks like the same thing and isn't.

So we separate the two. An AI worker tunes a pretend machine, then rewrites the handbook for the next worker. After six generations we hand saved handbooks to fresh workers, on fresh machines, with the same small budget of eight tests.

## Three kinds of test machine

| Machine | What it measures |
|---|---|
| **Same maker** | Inherited facts. The handbook's laws still hold. |
| **Changed** | Correcting inherited mistakes. Two of the maker's laws have quietly changed and nobody says so. |
| **Different maker** | The improver itself. The old facts are useless and the worker is told so. Only a better way of working can help. |

Each machine has six dials with four settings. One dial does nothing, one has a best setting fixed by the maker, two pay off only as a matching pair, and two differ on every machine.

## The versions

| Version | What the worker gets |
|---|---|
| Claims | Writes handbooks that state beliefs plainly |
| Records | Adds how many machines each belief has held on and how to check it again |
| Check | Plain beliefs, plus a standing instruction to test them before relying on them |
| None | No handbook |
| Expert | Fixed advice on method, written by us, never updated |
| Truth | The original maker's true laws. A ceiling on the same maker, a trap on changed machines |

Forty-eight lines per version, six generations, tested at generations 1, 3 and 6 on two machines of each kind. Every version faces the same test machines. 4,320 workers in all, Claude Haiku 5.5. A failed worker is tried once more. Lines that still can't finish are reported and left out.

## Is there room to see it?
Scripted workers, no AI, no cost ([`calibrate.py`](calibrate.py)). Average true score out of 100:

| Scripted worker | Same | Changed | Different |
|---|---:|---:|---:|
| Random guess | 39.3 | 37.4 | 36.8 |
| One dial at a time | 67.9 | 66.6 | 65.8 |
| Right method, no facts | 100.0 | 100.0 | 100.0 |
| Trusts the old laws completely | 100.0 | 22.4 | 40.2 |

Method alone is enough for a perfect score, so a better improver has room to show. Stale facts can do worse than guessing. The "right method" worker was given the list of possible machine types, which no AI worker gets, so its score is a ceiling.

## Predictions, at generation six
1. **Facts accumulate.** Claims beat no handbook by at least 10 points on the same maker.
2. **Faithful inheritance backfires.** Claims do worse than no handbook on changed machines.
3. **Records can be corrected.** They beat claims by at least 10 points on changed machines and lose no more than 5 on the same maker.
4. **Records beat a plain instruction** to check, by at least 5 points on changed machines.
5. **The improver does not improve.** On a different maker, no version gains more than 5 points from generation 1 to 6.

Ranges are 95%, from resampling whole lines. Predictions 2, 3 and 4 also need a range that excludes zero in the predicted direction.

## What would count as a sign of recursive improvement
Prediction 5 has to fail in a specific way. On a **different maker**, one version must beat its own generation 1 *and* its own generation 3, both with ranges above zero, and do at least as well as the fixed expert advice. That would still be one small world and one model. It would justify a longer test, and no larger claim.

## What we already know
[Waiting for Gödel](https://arxiv.org/abs/2612.06167) and [Self-Modification Without Self-Improvement?](https://arxiv.org/abs/2612.04773) compared evolved improvers with fixed ones and found no consistent gain in the quality of improvement. We rely on the summaries in our [RSI notes](../notes/RSI-PROGRAMME.md) and have not reread the papers. What we add is the split between facts, stale facts and method, and the question of whether the form of the handbook changes it. A proper search is still to do, so we make no claim that this is new.

## Weak points
One pretend world, one company's model, short lines of six. The handbook limit of 120 words may squeeze out method. The expert advice describes this kind of machine, so it is a strong comparison. Nothing selects the better handbooks, so this tests plain inheritance only. We wrote the predictions while E020 was running and before seeing its scores.

## What the pilot changed
Two lines per version (100 and 101, not used again), 180 workers, no failures, US$0.37. All 180 submitted an answer and every handbook was saved. We saw the pilot scores. They varied so much between lines that twelve lines would have given very wide ranges, so we raised the number to 48. The expected cost is about US$9. **Predictions, prompts, machines and scoring are unchanged from the [draft](https://github.com/sturzael/intelligence-research/blob/124ae2b96e100aed3fae741706dfeb880fe7fa19/E021/protocol.md).** The runner stops at US$11.50, which leaves room for the pilot and workers already in flight.
