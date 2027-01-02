# E023: Judge an improver by its descendants

**Locked 2 January 2027, before the scored run.** US$0, local computing only, no AI model. Started at Elliot Sturzaker's request to run other experiments in parallel with E021.

## The idea
In [E022](../E022/README.md) a loop that kept whichever version *solved* better did nothing to protect its ability to *improve*. The obvious repair is to keep whichever version **leaves better descendants**. Does that make the improver improve, and does it keep going?

## Design
Same world as E022. Boldness, the size of the changes an improver makes to itself, starts far too low at 0.03, so there is something to fix.

| Version | How boldness changes |
|---|---|
| **Descendants** | 20 rounds. Propose a new boldness. Grow a solver from scratch for 30 generations with the old and the new, on a practice family never seen before. Keep the one whose final solver is better on three fresh problem sets. |
| **Self** | E022's loop, judged by solving, with the same number of solver runs (63 generations per round) |
| **Coin** | The same proposals as Descendants, kept by coin toss |
| Set | Hand-set boldness of 0.1, 0.2, 0.4 and 0.8, to show what was possible |

**Measure.** Put the boldness from rounds 5, 10 and 20 into an untrained improver, in an unfamiliar family used nowhere else. Give it 30 generations and score its solver. 128 lines: seeds 1 to 8, 16 each.

## Predictions
1. Descendants at round 20 beats the start.
2. Descendants at round 20 beats Self on the same budget.
3. Descendants at round 20 beats Coin.
4. **It slows down.** The gain from round 10 to 20 is smaller than from the start to round 10.
5. **It does not beat us.** Descendants at round 20 does not beat the best hand-set value.

1 to 4 need a 95% range that excludes zero, from resampling lines. 5 passes if the range does not sit wholly above zero. A 36-line pilot (seeds 901 to 903) pointed the same way on all five, so these are checks on fresh seeds, not blind guesses.

## How to read it
1 to 3 passing means an improver can be improved on purpose, in a toy, if that is what we select for. 4 or 5 failing would hint at something more. With one number to tune, a ceiling is expected: **this cannot show open-ended improvement.**

## Weak points
Descendants is judged on practice problems of the same form as the test, so success is not surprising. The comparison that matters is against Self on an equal budget. Judging by descendants is an old idea in evolutionary search (often called meta-evolution). We have not searched the literature and claim nothing new.
