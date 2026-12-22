# How quickly can intelligence improve intelligence?

Small, reproducible experiments on how learners get better, and whether one learner can make the next one better still.

> The ambition is to discover new ways of building intelligence, rather than becoming exceptionally knowledgeable about how everyone else is building it.

**[Read the report](How-Does-Intelligence-Improve.md)** · **[Current plan](PLAN.md)** · **[Ideas](IDEAS.md)** · **[Evidence](EVIDENCE.md)**

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/experience-dark.svg">
  <img alt="Median training steps to correct a mistake: 41 with no experience, 24 after 1,000 steps of experience, and 23 with no experience but starting weights scaled up." src="assets/experience-light.svg" width="100%">
</picture>

Experience looked like it made a network quicker to correct itself. Then a network with no experience, just larger starting weights, did it as quickly. A simple explanation matched the exciting one, so we [corrected the claim](reviews/2026-12-22/README.md).

## What we've found so far

| Question | Result | What it means |
|---|---|---|
| Does experience make mistakes cheaper to fix? | 24 steps with experience, 41 without, 23 with scaled-up weights | We can't credit experience until it beats the weight-size control. |
| Can two networks invent a better code than a standard one? | Learned code 84.15%, simple fixed code 93.16% | A shared reference beat a private language in this test. |
| Can ruling out methods help choose the next experiment? | 253 successes, against 260 for a fixed order | No evidence that it helps. The gap is within the noise. |
| Can a planner choose which test to run? | A simple planner matched the best possible in the main check | That version is closed. Clues that only help together are harder. |

These are small studies. **We have not shown compounding improvement**, where each generation makes the next one better at improving. The [evidence review](EVIDENCE.md) lists every result, including the failed ones and those with missing records.

## What's next

**[B02: which clues belong together?](PLAN.md)** A proposed test of how cheaply a learner can spot clues that are useless alone but decisive as a pair. If simple methods already solve it, we stop and move on.

It is the first stage of a longer path:

**Discovery** → Learning → Representation → Perception → Collective intelligence → Compounding

## Find your way around

| Start here | What's inside |
|---|---|
| [Report](How-Does-Intelligence-Improve.md) | The full story of the experiments, in plain language |
| [Plan](PLAN.md) | The current build, the work queue and the rules for stopping |
| [Ideas](IDEAS.md) | Everything we might try, with links to the longer write-ups |
| [Questions](QUESTIONS.md) | The open questions behind the work |
| [Evidence](EVIDENCE.md) | Results, gaps and what each study can support |
| [Literature review](LITERATURE-REVIEW.md) | The closest existing papers and what they already cover |
| [22 December review](reviews/2026-12-22/README.md) | Reruns, extra checks and corrections |

**Experiments with code and data:** [E015, removing the lesson](E015/README.md) · [E016, choosing the next experiment](E016/README.md) · [six earlier archives](evidence/)

<details>
<summary><b>Rerun the earlier experiments</b></summary>

<br>

From a clean checkout, with Python 3:

```sh
python unpack.py
cd restored/experiments/E014-P/Neural-Transfer
python -m pip install -r requirements.txt
python verify.py
python plot.py
```

- The [six archives](evidence/) hold 60 original source, protocol, log and result files. `unpack.py` restores them to a new folder and never runs the experiments.
- Some original scripts overwrite their outputs, so rerun them in a disposable copy.
- The WR pilots need PyTorch and have their own instructions.
- Some experiment IDs were reused in early notes. Go by the archive name plus the ID.

</details>

<details>
<summary><b>Add a result</b></summary>

<br>

1. **Before scoring,** write down the question, prediction, closest competing explanation, budget, data split, outcome and stopping rule.
2. **Save** the protocol and raw results with their seeds.
3. **Report every run** and its cost, including failed ones.
4. **Update** the [question](QUESTIONS.md) and link the [evidence](EVIDENCE.md).

A new conclusion needs a fresh test. A reanalysis should name the result it revisits.

</details>

## Join in

Have an idea, or know a paper that already answers one of ours? [Open an issue](https://github.com/sturzael/intelligence-research/issues/new?template=idea.md). Rough is fine.
