# E031: How many twists does it take to sort a row of cards?

**Proved 2 January 2027.** [Proof in words](PROOF.md) · [Lean files](lean/) · [Programs](check/) · AI agents found and wrote the proof. Lean 4.24 checked every step.

**Lay n cards in a row. A move takes four neighbouring cards and turns them by one place, so that one end card jumps to the other end. For every n from 6 up, every order can be sorted in ⌊n(n − 1)/6⌋ + 1 moves, and some order needs that many.**

| Cards | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|
| Moves needed in the worst case | 6 | 8 | 10 | 13 | 16 | 19 |

In the language of the field this is the exact diameter of the Cayley graph of S_n with the consecutive 4-cycles (i, i+1, i+2, i+3) and their inverses. The theorems are `diameter` in [Main.lean](lean/Main.lean) and `diameter_cayley`, the same with permutations as functions, in [Cayley.lean](lean/Cayley.lean).

## Where the question comes from
A [2026 paper from the CayleyPy project](https://arxiv.org/abs/2603.22195) (section 8.5) lists formulas for such puzzles, guessed from computer searches. For this one the printed formula is right when n leaves remainder 2 on division by 3. Otherwise it has −1 where the searches give +1, perhaps a slip. [Others](https://github.com/the-omega-institute/trureturing/issues/11712) had already noticed that it is false, and wrote that no corrected one was claimed. This is the corrected formula, with a proof.

## Why it is true
- **You need this many.** A pair of cards in the wrong order is an inversion. One move repairs at most three, and every move changes the number of inversions from even to odd or back. Those two facts together rule out one move fewer.
- **This many are enough.** Bring the three highest cards to the right-hand end and go on with the other n − 3. The budget allows n − 2 moves for that, and it always suffices unless the three stand at the far left in reverse order. Then work from the other end with the three lowest cards. If both ends are bad, one combined manoeuvre handles all six within the budget.
- **Small cases.** n = 6, 7 and 8 need some explicit sequences, which Lean replays.

## How it was checked
Breadth-first search through all orders gives the table above for n = 6 to 11, up to 39,916,800 orders. It also shows why the formula starts at 6: with 5 cards the answer is 7, not 4. Another proof checker, [nanoda](https://github.com/ammkrn/nanoda_lib), accepts all 2,622 definitions and theorems behind it.

**[E032](../E032/) extends this to every window size,** for long enough rows.

## Limits
- A small result about one puzzle. Its worth here is that the method went from a wrong published guess to a checked theorem in about a quarter of an hour.
- **Priority is uncertain.** AI systems are settling such conjectures quickly. We searched on 2 January 2027 and found no corrected theorem, but read the sources through a page summariser. Check again before citing it as new.

**Claim label: supported,** as mathematics.

```sh
bash E031/build.sh   # Lean 4.24.0 on PATH
```
