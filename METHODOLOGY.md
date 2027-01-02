# How we work

> The ambition is to discover new ways of building intelligence, rather than becoming exceptionally knowledgeable about how everyone else is building it.

## What would count as recursive self-improvement?

The ambition is to discover a repeatable mechanism for RSI. Distinguish
three questions in every relevant report.

- **Solving.** Does the system perform better now?
- **Improving.** Does its method produce more improvement on identical
  fresh starts, with a matched budget and held-out tasks?
- **Recursion.** Did a change the system made to its improvement method
  help it produce a further, independently verified improvement to that
  method? Does this persist over successive generations and fresh runs?

Report what stayed fixed, what people supplied and which changes the
system made. Count search, failed attempts, verification and transferred
work. Keep the final evaluation outside the learner's control. A proof
certifies its statement under its assumptions. A claim about learning
also needs evidence that the learner produced the change.

## What we believe

- **Invent, then check.** Reading tells us what's taken. It doesn't replace building something.
- **Challenge our own ideas first.** The best explanation is often the dull one.
- **Start small.** Use the smallest experiment that could change our minds.
- **Publish what fails.** Corrections and dead ends stay in the record.
- **Follow the best question.** We don't continue a series because we started it.

## Every experiment answers these first

1. What assumption are we challenging?
2. Who has already tested it, and what did they find?
3. What is different about our version?
4. What result would show it works?
5. What result would prove us wrong?
6. What is the simplest rival explanation, and which control rules it out?
7. What will it cost, and when do we stop?

Write the answers down before scoring anything. If the design changes later, say so.

## What we're willing to claim

| Label | What it takes |
|---|---|
| **Idea** | A question worth asking. Nothing run. |
| **Observation** | It happened in one setup. |
| **Supported** | It beat strong, simple alternatives with matched budgets. |
| **Replicated** | It held up on fresh runs and new tasks. |
| **General** | It held across different kinds of learner and environment. |

A pretrained model's behaviour tells us about that model. It isn't automatically a fact about intelligence.

**So far, we have observations and corrections.** We never call something new because a few searches found no match.

## Keep it reproducible

Each experiment has its own folder with the protocol, code, seeds, raw results and conclusion. We count every attempt, including failed ones, and the cost of training, checking and human help.

## Save work as it happens

Start with the newest [research log](RESEARCH_LOG.md) entry. Check the
branch, the last saved output and any running process before resuming.
Keep [PLAN.md](PLAN.md) as the one work queue.

- Before a long run, save its question, protocol, exact command, inputs,
  limits and destination. Keep partial output separate from frozen data.
  For a long sweep, save completed cases as they finish.
- At a result, failed approach, changed assumption or interruption,
  record what changed, the evidence, what remains uncertain and where
  to resume. Distinguish observed results, proofs and proposals. Link
  the scripts that produced a certificate as well as the proof.
- Keep updates brief. Aim to checkpoint changed work at least every
  five minutes while active. Mark incomplete work explicitly. Commit
  reviewed, public-safe changes and push to the authorised branch when
  permitted. Check that the remote revision contains the saved files.
  If the push fails, record what is still local. Avoid empty commits.
- On resumption, verify completed cases before repeating anything.
  Preserve failed runs and add corrections beside the original record.
  Finish with the tested revision, verification outcome, cost and next
  unresolved question. Record any gaps in a retrospective entry.

A checkpoint can be one short paragraph with a date, status, result,
links to evidence and the first unfinished step. Keep private material,
credentials and unrelated work out of this public record.

## How AI is used

Much of this work is AI-assisted. Elliot Sturzaker sets the direction, questions and priorities. AI agents help search the literature, write code, run experiments, analyse results and draft these pages. Reruns by an AI agent are useful checks, but they are not independent human replication.
