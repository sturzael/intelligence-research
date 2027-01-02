# E028: Does an improver that edits itself get better at improving?

**Locked 2 January 2027, before the scored run.** Local computing, no AI model in the loop. Elliot approved an open programme on recursive self-improvement within a budget. Claude chose and designed this test. It replaces the proposal "The next test" in [PLAN](../PLAN.md) and keeps its four inheritances and its swap.

## The question
Recursive self-improvement needs one thing that is rarely measured: **a method that got better at improving solvers must also be better at improving methods.** Call this carry-over.

1. If a method edits itself, does it end up better than the same method edited by a fixed, untrained editor, at equal work?
2. Does that depend on carry-over? We can switch carry-over off and leave everything else the same.
3. What should be handed down: the solver, the method, or both?

**What we challenge.** Plans for self-improving systems often take it for granted that better at the task means better at improving. **The dull rival:** any good editor will do, and nothing is gained by editing *oneself*. The `peer` arm tests that.

## Prior work
An [earlier test with a language model](https://arxiv.org/abs/2612.04773) found no gain from self-editing over a fixed editor (+0.003), but its own positive control failed. [Hyperagents](https://arxiv.org/abs/2603.19461) compared neither, solver, method and both. In [HGM](https://arxiv.org/abs/2510.21614) a system's score predicted its descendants' scores only weakly. [Lu et al.](https://arxiv.org/abs/2303.09478) and [Kirsch and Schmidhuber](https://arxiv.org/abs/2212.14392) studied learners that change their own learning rule. We found no one who measured carry-over itself, or switched it on and off. All of these were read in part, through a page summariser. The idea that selection on one trait moves another only through their correlation is standard in breeding.

## The world
- **Problems.** The table of real Lean theorems from [E025](../E025/): 15 proof moves, every script of up to three moves tried beforehand by Lean. Theorems that at least one script proves, split in two halves by name.
- **One kind of object.** A rule table: "if this condition holds, prefer this action by this much".
  - A **solver**'s actions are proof moves. Its 52 conditions say what has happened in this attempt. It gets six calls per theorem.
  - A **method**'s actions are nine kinds of edit, such as "add a random rule", "do more of something that was part of a success" or "forget a rule". Its 20 conditions say how the editing has gone. The edits don't know what the table is for, so a method can edit solvers and methods, itself included.
- **Learning.** Each edit gives a changed copy. It replaces its parent only if it does strictly better on the same problems with the same luck. This judge is fixed and out of reach of the learner.
- **Judging a method.** By the 8 untrained solvers it grows with 60 edits each, on practice families. The unit of work is one solver trying one theorem. All comparisons are charged, kept or not.

## The arms
200 lines, 40 for each of the five kin groups that E025 scored. A line practises only on families of the other four groups. Eight rounds of 30 edits to its method, 9,408,000 attempts a line in every arm, exactly.

| Who edits the method | |
|---|---|
| **fixed** | the untrained method, in every round |
| **self** | its own newest version |
| **peer** | the newest version of another line, so an editor just as evolved, but not itself |
| success | a hand-made method that likes to imitate successes, which did well in the pilots |
| coin | the untrained method, and luck decides which copies are kept |

**The switch.** In the *same* world, a label in a method's table means the same kind of edit whether it edits a solver or a method. In the *shuffled* world, each label means another kind of edit when a method is edited, drawn once per line. Every edit is still available at both levels. Only carry-over is broken. An untrained method picks labels evenly, so for `fixed` the two worlds differ only by luck. That gives a noise floor.

**The swap.** Identical untrained methods get 30 edits from the evolved or from the untrained editor.

**Carry-over, measured directly.** 200 random methods, each scored at improving solvers (twice) and at improving methods (four times), in both worlds.

**What to hand down.** At equal work: nothing; the method after eight rounds; a solver trained through the practice families by the untrained method; or both, half the work each. Then up to 1,000 edits on unfamiliar families. "Switch back" hands down the same solver as "both" but returns to the untrained method.

Scores are the share of theorems proved in the exam half of the line's own kin group, which it never practised on.

## Predictions
| | We predict | Pilot, points |
|---|---|---|
| 1 | Same world: **self beats fixed**, average of rounds 5 to 8 | +2.1, then +2.6 |
| 2 | **That advantage is larger in the same world than in the shuffled one,** same rounds | +4.4, then +2.6 |
| 3 | Swap, same world: the evolved editor beats the untrained one on fresh methods | +5.1 |
| 4 | Random methods: the correlation between the two skills is higher in the same world than in the shuffled one | +0.28, 12 methods |
| 5 | The inherited solver beats the inherited method, average of 10 to 1,000 edits | about +4, then +7.1 |
| 6 | On an inherited solver the evolved method is **worse** than the untrained one after 1,000 edits, because it was judged on short growth from nothing | about +2, then +2.2 |

**PASS** follows E025: average the lines of a kin group, then the groups. The range is the wider of 2.776 × spread of the five numbers / √5 and twice the error from the luck of the lines. Prediction 4 uses 4,000 resamplings of the methods, compared only within kin groups. Everything else is description.

**What would prove us wrong.** If self does no better than fixed in the same world, carry-over does not buy recursion here. If self does as well in the shuffled world, carry-over is not what matters.

## What was seen before locking
All choices were made on E025's three pilot groups: one run with 36 lines, then the whole pipeline with 12 and another seed ([record](pilot/)). In the shuffled world self lost to fixed by 2.6 points in the first and tied in the second, so we predict only the difference between the worlds. All predictions point the way the pilots did. The scored families were never used with this learner, but E025 published scores on them with another one.

## Weak points
- A toy learner. "Methods" are small tables, and the nine kinds of edit are ours. The learner chooses among them and cannot invent a new one.
- The conditions and edits were designed to work at both levels. So the same world is built to allow carry-over. The result is about what happens then, not about how common it is.
- Gains must stop, because the tables are small. This can't show improvement without end.
- Five groups, so only steady effects can pass. One family of problems.

**Cost:** about two hours on four cores. **Stop:** one run of [all.sh](all.sh) with seed 28. A second program, written by someone who has not seen this code, then repeats the main arms.
