# How can intelligence correct what it inherits?

Small, reproducible experiments on how learners improve, pass on what they know and escape their own mistakes.

> The ambition is to discover new ways of building intelligence, rather than becoming exceptionally knowledgeable about how everyone else is building it.

**[Research log](RESEARCH_LOG.md)** · **[Current plan](PLAN.md)** · **[Evidence](EVIDENCE.md)** · **[Ideas](IDEAS.md)** · **[How we work](METHODOLOGY.md)**

**[When is one bit enough?](discovery/D15/)** A puzzle solver learned rules that lost 1,744 targets. We proved exactly how large a puzzle it needs to test for those rules to transfer. [Try the checker](discovery/).

**[What changes when the swap moves?](discovery/representation/)** At a move limit of half the starting ring size plus one, swapping opposite positions needs six tag values on four tiles and four on every larger even ring.

**[Can a learner repair a rule?](discovery/representation/experiments/R05/)** One extra move broke the [previous solution](discovery/representation/experiments/R04/). The learner selected a different rule. Lean checked it for every allowed gap and established the exact number of tag values needed.

## The problem

AI agents increasingly rely on notes left by earlier agents. We gave agents a working tool and one wrong note saying it couldn't do the job.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/stale-note-dark.svg">
  <img alt="Share of runs where the agent wrongly said it could not do the task: Haiku 80%, Sonnet 60%, Opus 10%. Without the note, all three were 0%." src="assets/stale-note-light.svg" width="100%">
</picture>

In just over half of the false denials, the agent had already seen the tool that worked. This comes from our [450-run pre-registered pilot](https://github.com/sturzael/false-cant-pilot), which grew out of a failure in a real AI agent.

## What we're asking next

**What should a note contain so the next learner uses it when it's true and drops it when it's false?**

Other researchers have already shown that agents trust stale notes. We want to find out which kinds of note keep their value and can still be overturned, then whether that holds down a chain of handovers. The [plan](PLAN.md) sets out the test, what it must beat and what would prove us wrong. **It hasn't been run yet.**

## We try to break our own results

One early experiment seemed to show that experience helps a network correct itself faster. Then we tried a network with no experience and larger starting weights.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/experience-dark.svg">
  <img alt="Median training steps to correct a mistake: 41 with no experience, 24 after 1,000 steps of experience, and 23 with no experience but starting weights scaled up." src="assets/experience-light.svg" width="100%">
</picture>

It did just as well, so we [corrected the claim](reviews/2026-12-22/README.md).

## What we've found so far

| Question | Result | What it means |
|---|---|---|
| Can one wrong note override a working tool? | False denials in 80%, 60% and 10% of runs across three models | Yes, in this pilot. It needs repeating with other models and more realistic tasks. |
| Does experience make mistakes cheaper to fix? | 24 steps with experience, 41 without, 23 with larger starting weights | We can't credit experience until it beats that control. |
| Can two networks invent a better code than a standard one? | Learned code 84.15%, simple fixed code 93.16% | A shared reference beat a private code in this test. |
| Can ruling out methods help choose the next experiment? | 253 successes, against 260 for a fixed order | No evidence that it helps. The gap is within the noise. |

These are small studies, and we don't claim a breakthrough. The [evidence review](EVIDENCE.md) includes the failed results and those with missing records.

## Find your way around

| Page | What's inside |
|---|---|
| [Plan](PLAN.md) | The current question, the test and the alternatives we considered |
| [Evidence](EVIDENCE.md) | Every result, its limits and what it can support |
| [Report](How-Does-Intelligence-Improve.md) | The story of the earlier experiments |
| [Questions](QUESTIONS.md) | The bigger questions behind the work |
| [Ideas](IDEAS.md) | Everything we might try |
| [Literature review](LITERATURE-REVIEW.md) | What others have done, and how it changed our plans |
| [How we work](METHODOLOGY.md) | Our principles, standards and use of AI |

**Code and data:** [E015, removing the lesson](E015/README.md) · [E016, choosing the next experiment](E016/README.md) · [22 December reruns](reviews/2026-12-22/README.md) · [six earlier archives](evidence/) · [earlier notes](notes/README.md)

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

## Join in

Know a paper that already answers one of our questions, or have a better one? [Open an issue](https://github.com/sturzael/intelligence-research/issues/new?template=idea.md). Rough is fine.

Created by [Elliot Sturzaker](https://github.com/sturzael), with substantial help from AI agents. [How AI is used](METHODOLOGY.md#how-ai-is-used).
