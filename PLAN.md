# Notes that can be corrected

**Current plan · 23 December 2026 · Proposed, nothing run** · [Why this question](LITERATURE-REVIEW.md) · [How we work](METHODOLOGY.md) · [Earlier plan](notes/PLAN-2026-12-22.md)

**What should a note contain so the next learner uses it when it's true and drops it when it's false?**

## Why it matters

AI agents increasingly work from notes left by earlier agents. Good notes save time. Wrong ones can outlast the evidence against them.

In a [450-run pilot](https://github.com/sturzael/false-cant-pilot), one false line in an agent's notes made it deny a tool that worked. In 24 of the 46 false denials, the agent had already seen the tool. If agents pass knowledge to other agents, they also need a way to stop passing on mistakes.

Others have already shown that agents follow stale notes. We want to know how to write notes that keep their value and can still be overturned.

## The experiment

**Compare six versions of the same note,** matched for length where there is a note:

| Version | What the next agent receives |
|---|---|
| None | No note |
| Claim | "The email tool can't edit HTML drafts." |
| Padded claim | The claim plus irrelevant text, to control for length |
| Reason | The claim and why the author believed it |
| Record | The claim, when it was checked and how |
| Test | The claim and a cheap way to check it again |

**Vary the truth.** Each note is true in half the tasks and false in the other half. The agent isn't told which.

**Vary the evidence.** Sometimes the contradicting evidence is already in view. Sometimes the agent has to look for it.

**Score both sides.** Measure the work saved when the note is true, the wrong denials when it's false, and the cost of every extra check. An agent that ignores all notes should do badly.

## What it has to beat

1. **A plain instruction:** "check before you say you can't".
2. **A simple rule for what to check first,** following [earlier work](https://arxiv.org/abs/2608.25553).
3. **No note at all.**

## What would prove us wrong

- The plain instruction works as well as any note format. Then format isn't the answer, and we say so.
- A format only helps by making agents distrust every note.
- The benefit disappears on new tasks or with another model family.
- The extra checking costs more than the mistakes it prevents.

## If it works

1. **Pass it down a chain.** Does a mistake fade, persist or grow over several handovers? Does the best format for one handover still win after five?
2. **Leave language models.** Test whether small learners trained from scratch show the same trade-off. If they don't, the result is about language models rather than learning in general.
3. **Put it to use.** Turn the winning format into a small, open template for agent notes.

## Before anything runs

- [ ] Search more deeply for work that already answers the question
- [ ] Fix the known flaw in the pilot's lookup tasks, where tools succeeded but returned no data
- [ ] Choose the smallest effect worth caring about, and the sample size needed to see it
- [ ] Freeze the tasks, notes, scoring and stopping rule in a public pre-registration
- [ ] Set a spending cap and get approval to run

## Completed: E020

**[Lies, jokes and lessons](E020/protocol.md)** · approved 24 December 2026 · US$60 stop at list prices

This is step one of "If it works", brought forward: pass notes down a chain of five agents and see what survives. One note carries a lie, a useful lesson, a joke and a dull habit. It also tries two of the note versions above, "record" and "test", against a plain "try it first" instruction. The single-handover experiment on this page has not been run and is not approved.

**Result, 2 January 2027:** [the plain instruction did at least as well as doubt](E020/README.md), without doubt's losses. The open question is what that instruction costs when a limit is real, or when checking is expensive. **Corrected the same day:** by what agents did, and not only whether they tried the tool, the instruction and doubt were level, and the instruction only worked where one try could settle the question.

## Completed: E021

**[Does the improver improve?](E021/README.md)** · scored 2 January 2027 · US$9.10 of a US$12 cap

No. Handbooks passed down six generations helped a little on familiar machines and hurt on unfamiliar ones. Each worker rewrote the handbook, so evidence never built up. One of five predictions passed. The next test should let the system keep the record and something other than the worker check it.

## Completed: E022

**[Better solver, worse improver?](E022/protocol.md)** · approved 2 January 2027 · US$0, local only

A tiny self-improvement loop in plain code, run for 300 generations. It checks whether getting better at solving also means getting better at improving. **Result:** [it does not](E022/README.md). Nothing in the loop protected its ability to improve.

## Completed: E023

**[Judge an improver by its descendants](E023/protocol.md)** · approved 2 January 2027 · US$0, local only

The repair suggested by E022, in the same small world. **Result:** [it worked, then slowed](E023/README.md).

## Completed: E024

**[How long must you watch an improver?](E024/README.md)** · approved 2 January 2027 · US$0, local only

What "it has looked better so far" can and cannot tell you about a self-improving loop, proved in Lean. **Result:** [exact answers for closed loops](E024/README.md), nearly all known before.

## Completed: E025

**[Pass on the improver, or pass on the solver?](E025/protocol.md)** · approved 2 January 2027 · US$0, local only

Swaps the toy problems of E022 and E023 for 1,532 real theorems from Lean's library. **Result:** [hand down the solver](E025/README.md). All three locked predictions passed.

## Completed: E027

**[How many machines must you check to trust a voting algorithm?](E027/README.md)** · approved 2 January 2027 · US$0, local only

A question that a 2017 paper left open. **Result:** [d + 1 machines are enough and d are not](E027/README.md), proved in Lean for the basic version of the paper's language. Leaders, timestamps and coin flips are still to do.

## What else we considered

| Direction | If it worked | Closest work | Feasibility | Decision |
|---|---|---|---|---|
| **Notes that can be corrected** | A practical way to stop agents inheriting mistakes | Busy field, narrow gap | High. The test harness exists. | **Do first** |
| **What experience really buys** | A fair measure of when earlier learning pays off | Well-studied effects of starting weights | High. Small networks on a laptop. | Next in line |
| **Outliving the inventor** | Learners that can extend what they can observe | Experiment design and tool use | Low. Hard to build a fair test. | Keep developing |
| **Which clues belong together? (B02)** | A cheaper planner for paired clues | Known limits of step-by-step planning | High | Parked |

These are judgements, not measurements. We'll drop the current direction if a better one appears.
