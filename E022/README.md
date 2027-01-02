# E022: Better solver, worse improver?

**Scored 2 January 2027.** [Protocol, locked first](protocol.md) · [Code](loop.py) · [Raw scores](raw/) · [Summary](summary.json) · US$0, no AI model

**A tiny self-improvement loop made its solver better, even on unfamiliar problems. Over the same 300 generations, its ability to produce better solvers from a fresh start got worse. Nothing in the loop was protecting it.**

Scores are log10 of the fall in error. 1 means ten times smaller, 2 a hundred. 128 lines.

| Generation | 0 | 10 | 30 | 100 | 300 |
|---|---:|---:|---:|---:|---:|
| **Solving** an unfamiliar family | 1.16 | 1.39 | 1.46 | 1.57 | 1.51 |
| **Improving:** solver grown from scratch using that generation's boldness | 1.68 | 1.65 | 1.56 | 1.47 | 1.40 |
| Same, when boldness only drifted at random | 1.68 | 1.62 | 1.54 | 1.44 | 1.42 |

## Predictions: four of four passed

| | Prediction | Difference, 95% range |
|---|---|---|
| 1 | The loop builds on itself | +0.35 (0.28 to 0.41) over generation 0, +0.12 (0.06 to 0.19) over restarting |
| 2 | Part of the gain is only facts | +0.26 (0.20 to 0.32) on its own family |
| 3 | Rewriting its own boldness does not pay | −0.05 (−0.14 to 0.04) against leaving it fixed |
| 4 | The later improver is worse | −0.29 (−0.35 to −0.23) |

A pilot had pointed the same way, so these confirm a pattern on fresh seeds. They were not blind guesses.

## The correction that matters
**The loop did not clearly cause the decline.** Random drift did the same damage: the two differ by −0.02 (−0.09 to 0.05). We began near the best boldness, so almost any change was likely to hurt. The supported reading is narrower than our title: choosing versions by how well they *solve* gave no protection to how well they *improve*.

## Why it matters here
- **A solving test can't show recursive improvement,** even on unfamiliar problems. Generation 300 would pass one and was a worse improver. This applies to our own [E021](https://github.com/sturzael/intelligence-research/blob/claude/e021-improver-handbooks/E021/protocol.md): its "different maker" test measures method, and a pass there would still need a transplant test like this one.
- Gains were quick and then stopped. The first ten generations gave +0.23. Generations 100 to 300 gave −0.07 (−0.13 to −0.01).

## Limits
One toy world, one number standing in for "the ability to improve", and a mechanism that is decades old. We have not searched the literature and claim nothing new. **Claim label: observation.**

```sh
seq 1 8 | xargs -P 4 -I{} python3 E022/loop.py /tmp/seed{}.json --seed {} --lines 16   # needs numpy
python3 E022/score.py E022/raw
```
