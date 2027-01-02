# E030: What can't a self-improver get past?

**Proved 2 January 2027.** Lean 4.24, no gaps, about 10 seconds to check. AI agents wrote the proofs. **Nearly all of this is known or elementary.** We wrote it down exactly so that [E028](../E028/) and later tests have something firm to lean on.

**A loop that edits its own editor beats a fixed editor when better solvers are also better editors. If they are not, it can lose for ever, even though every single edit helps. And however clever the loop gets, two walls stay: the exam it is judged by, and the examples it has seen.**

## When does editing yourself pay?
Objects edit objects, themselves included. One loop keeps the first editor. The other always uses its newest version. [Editor.lean](Editor.lean)

| | |
|---|---|
| `carry_over_suffices` | If better solvers are never worse editors, the self-editing loop is never behind. |
| `skill_must_carry_over` | Without that it can lose for ever. There are three objects, no edit ever lowers anyone's score, and self-editing is strictly worse from the second step on. Two objects are too few for this (`two_objects_are_too_few`). |
| `gap_unbounded` | If it pays, it can pay without limit: n + 1 against 2^n. |
| `verdict` | In the simplest model each edit adds the editor's skill to the score, and r times that to the editing skill. A fixed editor gives a straight line. Self-editing grows by the factor 1 + r each round. It wins if r > 0, ties if r = 0 and loses if r < 0. |

So "does it improve at the task?" is the wrong question. **The sign of r is what decides,** and r can be measured.

## The walls

| Wall | In words | |
|---|---|---|
| **The exam** | A fixed exam of q questions, where a new version must beat the old one by at least m, accepts at most q / m new versions. What made them makes no difference. | `exam_wall` in [Exam.lean](Exam.lean) |
| **The examples** | On tasks it has not seen, any learner is wrong exactly half the time, averaged over all worlds. With T random examples from N tasks, some world costs it at least half of what it has not seen. | `some_world_defeats` in [Samples.lean](Samples.lean) |
| **Who chooses the questions** | To find one threshold among 2^m, m chosen questions are enough and fewer are not. A list fixed in advance must contain all 2^m − 1. | `exactly_m_questions`, `fixed_list_needs_every_task` in [Ask.lean](Ask.lean) |

The last row is the hopeful one. No learner gets past a fixed set of examples, but one that may **choose what to look at** can need exponentially fewer. Real problems have structure, so the second wall is a statement about all worlds at once and not about ours.

## Known sources
The second wall is the "no free lunch" argument. The third is binary search with the decision tree bound. The first is counting. The growth model is compound interest. We did not search for earlier versions of the three-object example.

**Claim label: supported,** as mathematics about these definitions. None of it shows that a real system has r > 0.

```sh
bash E030/build.sh   # Lean 4.24.0 on PATH
```
