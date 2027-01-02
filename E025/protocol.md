# E025: Pass on the improver, or pass on the solver?

**Locked 2 January 2027, before the scored run.** US$0, local computing only, no AI model. Approved the same day, when the owner asked to replace the toy world, use Lean and run the next step.

## The question
A system that improves itself can hand its successor two things: **what it has learned** (the solver) or **how it learns** (the improver). Hopes for recursive self-improvement rest on the second.

1. At equal work, on subjects neither has seen, which is worth more?
2. If you pick improvers by what their descendants achieve, how far ahead should you look?

Both are old questions. [Others got there first](../LITERATURE-REVIEW.md), above all on the second. We did not find them compared at equal work on real problems.

## The world
- **Real theorems.** 4,773 were drawn by a fixed seed from the 35,125 named theorems in Lean 4.24's own library, in 24 families such as lists, hash maps and bit vectors. We ran 4,053 and use the 1,532 that at least one script below can prove.
- **Real proofs.** A *solver* writes proofs of up to three moves, chosen from 15 such as `simp`, `omega`, `rfl` and `induction`. Lean tried all 3,375 scripts on every theorem beforehand. A proof counts only if Lean's kernel accepts it and it does not rest on the theorem itself.
- **A tiny learner.** The solver is 45 numbers: how much it likes each move at each step. It never looks at the theorem, so it is one mix of moves for a whole family. The *improver* is 46 numbers: how boldly to change a solver, and how much more or less boldly for each of the 45. Each generation makes one changed copy, and the copy replaces the solver if it proves more of the same 20 practice theorems.

The problems are real. The learner is a toy.

## What gets handed down
Every line gets the same work: 1,075,200 *solver tests*, each one solver trying 20 theorems with four guesses.

| Arm | What the line hands down |
|---|---|
| **Solver** | A trained solver, grown with a fixed boldness of 0.05 or 0.1 through the practice families, 100 generations at a time |
| **Look 1, 10, 300** | An improver. 16 changed copies each grow 8 untrained solvers that many generations. The best 4 are averaged. Repeat. |
| Own solving | An improver that is kept or lost with the solver it just made, as in [E022](../E022/README.md). With 1 or 16 versions alive, and a new untrained solver every 10 or 100 generations. |
| Search 10, 1000 | The best of 16 fixed values of boldness, judged that many generations ahead |
| Count | A rule of thumb: be bolder with the moves that work most often. It gets a tenth of the work. |
| Coin | Look 10 with the best 4 picked by luck |
| Shuffled | Look 10's improver with its 45 settings shuffled, so only its overall boldness is left |
| By hand | Fixed boldness 0.1 to 3.2, no practice |

In the arms that learn an improver, half the lines start timid (boldness 0.1) and half bold (3.2). One fixed start would have decided the winner for us: a reviewer found this in our first draft.

## The test
Each line belongs to one of five kin groups: maps, machine numbers, logic, small types or programs. It practises only on families from the other four. Then what it hands down goes into 24 solvers on each family of its own group. An inherited improver starts with an untrained solver. An inherited solver comes with its fixed boldness.

We score after 10, 30, 100, 300 and 1,000 generations: the exact chance of proving each theorem in the half of the family that nobody practises on. 16 lines a group, 13 families, 579 exam theorems.

## Predictions
| | We predict | In the pilots, points |
|---|---|---|
| 1 | **Hand down the solver.** Solver 0.05 beats Look 10, averaged over the five scores. | +2.9 (+0.3 to +5.6) |
| 2 | **Look as far ahead as you will use it.** From 10 to 1,000 generations, Search 1000 gains more than Search 10. | +4.6 (+3.1 to +6.2) |
| 3 | **Judge by descendants.** Look 10 beats the best-tuned own-solving arm (16 versions alive, 10 generations a solver), averaged over the five scores. This counts only if the timid and the bold starters each come out ahead on their own. | +2.0 (−1.9 to +5.9) |

## When a prediction passes
Average the 16 lines, then the families, so each kin group gives one number per comparison. The result is the average of the five. Its 95% range is that average plus or minus the larger of two things: 2.776 × the spread of the five numbers / √5, and twice the error that the luck of the lines could cause by itself.

**PASS:** the whole range is on the side we wrote down. **OPPOSITE:** the whole range is on the other side. Otherwise **not settled**. On made-up data with no difference, this rule calls a false win at most 2.7% of the time. Everything outside the three predictions is description.

## What was seen before locking
- **Every choice was tuned on three other groups:** sequences, numbers and solvers, 8 families. Each arm that learns an improver had the same seven settings to choose from. [Tuning record](tuning.jsonl). The three predictions come from there, so this run asks whether they hold on unfamiliar families.
- **About the scored families** we had seen how many theorems are provable, how often a flat guess works, and the best single script. Learning curves for a pool that included Fin, Logic and Option were seen in the first pilots. No improver or solver was chosen on them.
- Three reviews attacked the draft. They led to the split start, a stricter proof checker (the first accepted some proofs that Lean had refused) and the rule above.

## Weak points
- **This is not recursive.** The rule that changes improvers never changes.
- **Most of the theorems are easy.** 71% fall to a single move. About half of the exam theorems have a practised twin: one that exactly the same scripts prove. We also score the other half alone.
- **The solver is blind to the theorem,** so what it can learn is which moves work in this library. The result is about inheriting that.
- One library, 15 moves, three steps, and only provable theorems. Five groups is few, so only steady effects can pass.
- **Small print.** `grind` runs as `grind only`. Six moves are our own wrappers, such as "induction on the first variable". A move that fails is skipped. Each move gets 1% of Lean's usual work limit. A proof may use later lemmas, as long as they do not rest on the theorem. 20 practice theorems are drawn with repeats, from as few as 13. 2,518 theorems had no proof in our first run. We rechecked 216 of them with the stricter checker and dropped the rest. Settings stay within −4 to 4, and boldness within 0.0067 to 20. Arms that keep changing their improver hand down its average over the second half of their work.
