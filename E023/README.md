# E023: Judge an improver by its descendants

> **Added 2 January 2027, after a proper literature search: the idea and the result were already known.** See [the notes at the end](#notes-added-after-the-literature-search). The original text and numbers are unchanged.

**Scored 2 January 2027.** [Protocol, locked first](protocol.md) · [Code](descend.py) · [Raw scores](raw/) · [Summary](summary.json) · US$0, no AI model

**Judged by its own results, an improver barely got better at improving. Judged by the solvers its descendants ended up with, on the same budget, it improved more than twice as much. It was still rising when we stopped, but more slowly, and it stayed below settings we chose by hand.**

Each score is for a solver grown from scratch, in an unfamiliar family, using only the inherited "boldness". Log10 of the fall in error, 128 lines.

| How improvers were chosen | Start | Round 5 | Round 10 | Round 20 |
|---|---:|---:|---:|---:|
| **By their descendants** | 1.22 | 1.39 | 1.44 | **1.56** |
| By their own solving, same budget | 1.22 | 1.37 | 1.35 | 1.37 |
| By coin toss | 1.22 | 1.29 | 1.30 | 1.33 |
| Best hand-set value | | | | 1.67 |

| | Prediction | Difference, 95% range | Passed? |
|---|---|---|---|
| 1 | Beats the start | +0.34 (0.29 to 0.39) | Yes |
| 2 | Beats judging by solving | +0.19 (0.12 to 0.26) | Yes |
| 3 | Beats a coin toss | +0.23 (0.17 to 0.29) | Yes |
| 4 | Gains slow down | First ten rounds beat the last ten by 0.11 (0.01 to 0.20) | Yes, narrowly |
| 5 | Does not beat the best hand-set value | −0.11 (−0.17 to −0.05) | Yes |

A pilot pointed the same way on all five, though its range for prediction 4 included zero.

## What we take from it
**What you select for is what you get, one level up as well.** If we want a system that improves at improving, scoring its own work is a weak signal. Scoring what its successors achieve from a fresh start is a stronger one. That gives us a concrete design for a loop with AI agents.

## What it does not show
- **This is not open-ended improvement.** The gains slowed and never passed the hand-set value. One number can only be tuned so far.
- The practice problems had the same form as the test, so success here is not surprising.
- One toy world and an old idea. We have not searched the literature and claim nothing new. **Claim label: supported in this toy world,** because it beat the simple alternatives on a matched budget. Nothing here says it carries over to AI agents.

```sh
seq 1 8 | xargs -P 4 -I{} python3 E023/descend.py /tmp/seed{}.json --seed {} --lines 16   # needs numpy
python3 E023/score.py E023/raw
```

## Notes added after the literature search

**This is a small replication.**
- [GESMR, 2022](https://arxiv.org/abs/2204.04817) used the same rule as a yardstick: try every size of change for 100 generations and keep the one whose run ends best. It also found a much cheaper rule that matched it, which we have not tried.
- With real AI agents, [STOP](https://arxiv.org/abs/2310.02304) scored improvers by what they produce in 2023, one step ahead. The [Huxley-Gödel Machine](https://arxiv.org/abs/2510.21614) looked further ahead in 2025. In December 2026 [ClinEvolve](https://arxiv.org/abs/2612.41292) and [Looped-RSI](https://arxiv.org/abs/2612.47265) both chose improvers by their offspring and reported better improvers.
- **Whether it works for real agents is disputed.** [Hyperagents](https://arxiv.org/abs/2603.19461) and [FreeEvolve](https://arxiv.org/abs/2610.09197) moved an evolved improver to a fresh agent and saw gains. [Waiting for Gödel](https://arxiv.org/abs/2612.06167) and a [matched-budget study](https://arxiv.org/abs/2612.04773) found no reliable gain from agents that rewrite how they improve.

**What we left out:** keeping many lines alive, a one-step look ahead, and how the answer changes with how far ahead you look. [E025](https://github.com/sturzael/intelligence-research/blob/claude/e024-watching-improvers/E025/README.md) tests all three on real theorems.
