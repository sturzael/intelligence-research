# Ideas to explore

[22 December literature review and revised priorities](LITERATURE-REVIEW.md)

**Which parts of learning survive a change of model, task or generation?** [Research questions](QUESTIONS.md) · [Previous results](How-Does-Intelligence-Improve.md) · [Add an idea](https://github.com/sturzael/intelligence-research/issues/new?template=idea.md)

The [current plan](PLAN.md) decides what we work on. Everything here is a backlog, and nothing in it is approved to run.

## Where we're putting our effort

| Direction | Question | Status |
|---|---|---|
| **Notes that can be corrected** | What should a note contain so the next learner uses it when it's true and drops it when it's false? | Current focus. Combines The last founder, The retired expert and Inherited suspicion. |
| **What experience really buys** | Once starting weight size is matched, does earlier learning still make the next correction cheaper? | Strong alternative. Follows our own [corrected result](reviews/2026-12-22/README.md). |
| **Outliving the inventor** | Can a newcomer rebuild a useful measurement after the original stops working? | Bigger bet. Refines the telescope experiment. |
| **Which clues belong together? (B02)** | How cheaply can a learner spot clues that only help as a pair? | Parked. We expect it to confirm a known weakness of step-by-step planners. |

## How does a learner discover something new?

| Idea | Question | Comparison |
|---|---|---|
| [Artificial childhood](notes/SOCIAL-EXPERIMENTS.md#artificial-childhood) | Does choosing what to investigate help a learner tackle a new problem? | Choose experiments or watch an exact replay. |
| The telescope experiment | Can a learner invent a way to measure something it previously missed? | Draft interpretation, still needs a protocol. Compare with an equally costly ready-made instrument. |
| [Native speakers](notes/SOCIAL-EXPERIMENTS.md#native-speakers) | When do learners invent a useful shared code? | Vary who sees what. Shuffle messages to check whether they matter. |

## What survives when the learners change?

| Idea | Question | Comparison |
|---|---|---|
| [Two islands](notes/SOCIAL-EXPERIMENTS.md#two-islands) | Can two groups with different conventions exchange a discovery? | Test hosts after a visitor leaves, with and without a demonstration. |
| [The last founder](notes/SOCIAL-EXPERIMENTS.md#the-last-founder) | Do newcomers make fresh discoveries faster after every founder leaves? | Compare teaching, inherited notes, starting over and one continuing learner. |
| [Model handover](notes/Where-Does-Improvement-Live.md) | Can a replacement discover new kinds of missing evidence? | Pass on examples, checks or a way to invent checks. Overlaps with Inherited suspicion below. |

## How does a group decide whom to trust?

These are behavioural tests. With pretrained models, report results separately for each model and prompt. To study how trust develops, repeat with initially untrained learners and anonymous signals.

| Idea | Question | Comparison |
|---|---|---|
| [The confident majority](notes/SOCIAL-EXPERIMENTS.md#the-confident-majority) | Does a group count one observation four times? | Four copies versus four independent observations, with sources shown or hidden. |
| [The retired expert](notes/SOCIAL-EXPERIMENTS.md#the-retired-expert) | How quickly does a group stop following advice that has become unreliable? | Keep advice fixed and vary reputation and environmental change. |

## Can experience lower the cost of the next discovery?

| Idea | Question | Comparison |
|---|---|---|
| [Reusable ideas · E019](How-Does-Intelligence-Improve.md) | When does a shortcut repay the work of inventing it? | Count creation, upkeep and failed reuse against a fixed library and starting fresh. |
| [Self-rewriting solver · SR-S](How-Does-Intelligence-Improve.md) | Can a successor produce better descendants on fresh tasks for the same cost? | Compare against a fixed search policy with a growing library and random edits. |

## Does encouragement change how a learner performs?

"Positive reinforcement" can mean two different things, so these are separate experiments.

| Idea | Question | Comparison |
|---|---|---|
| **Kind words** | Do agents do better work after praise, and does it last into the next task? | Praise, criticism, neutral feedback and none, matched for length and information. Include praise for wrong answers, and score false confidence as well as accuracy. |
| **Reward or penalty** | Does a learner trained from scratch do better when rewarded for successes, penalised for mistakes, or both? | Match the size and frequency of the learning signal, or the comparison only measures a faster learning rate. |

Praise in single prompts is already well studied, with small and mixed effects: one study found [more accuracy but also more flattery](https://arxiv.org/abs/2604.07369), another found [a weak effect that depends on the input](https://arxiv.org/abs/2604.02236). We have read search excerpts only. Longer agent work with tools looks less explored, but needs a proper search.

## Parked after the first literature review

The [RSI programme](notes/RSI-PROGRAMME.md) judged these insufficiently novel on their own. Keep them as comparisons until we identify a distinct prediction.

- **The blindness ratchet** — Can better internal scores conceal more missed events?
- **Sight against skill** — Does improving access to evidence help more than improving how the solver uses it?
- **Inherited suspicion** — Can a successor invent checks for a failure its predecessor never encountered?

## Tracking

Move an idea through papers checked, approved to run, run and closed. Link its protocol before testing and its results afterwards. Keep negative findings in the [evidence review](EVIDENCE.md).
