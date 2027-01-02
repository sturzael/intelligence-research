# E022: Better solver, worse improver?

**Locked 2 January 2027, before the scored run.** US$0, local computing only, no AI model. Started at Elliot Sturzaker's request to run other experiments in parallel with E021.

## The idea
Recursive self-improvement has two levels. A system can get better at **solving**. It can also get better at **producing better versions of itself**. Most tests only measure the first. Here we build a tiny loop in plain code, let it run for 300 generations, and measure both.

## The loop
A **solver** looks for a hidden point in twelve directions using 300 guesses. The **improver** is the set of numbers that steers those guesses, plus its own **boldness**: how large a change it makes when it proposes a new version of itself. Each generation both versions try the same six fresh problems, and the better one stays.

Problems come in families. Families differ in which directions are steep, so some of what an improver learns is a fact about its family and some is a general way of searching.

| Version | What changes |
|---|---|
| Frozen | Nothing |
| Random | New versions are kept by coin toss |
| Restart | Every proposal starts again from generation 0, and the best so far stays. Same tests, nothing builds up. |
| Fixed | Improvements build up. Boldness stays at the 0.2 we chose. |
| **Self** | Improvements build up, and the improver also rewrites its own boldness |

## Two measurements
1. **Solving.** Saved generations 0, 10, 30, 100 and 300 solve 120 fresh problems from the same family, a changed one and an unfamiliar one.
2. **Improving.** We take *only* the boldness from each saved generation and put it in an untrained improver in an unfamiliar family. It gets 30 generations. How good is the solver it ends up with? Six hand-set values show what was possible.

128 lines: seeds 1 to 8, 16 lines each. Scores are log10 of the fall in error, so 1 means ten times smaller.

## Predictions
1. **The loop builds on itself.** On an unfamiliar family, Self at generation 300 beats generation 0 and Restart.
2. **Part of the gain is only facts.** Self does better on its own family than on an unfamiliar one.
3. **Rewriting its own boldness does not pay.** Self does not beat Fixed on an unfamiliar family.
4. **The better solver is a worse improver.** Boldness from generation 300 gives worse results than generation 0 when transplanted.

1, 2 and 4 need a 95% range that excludes zero, from resampling lines. 3 passes if the range does not sit wholly above zero.

**All four were written after seeing a 36-line pilot that pointed the same way.** The scored run uses fresh seeds.

## What would count as recursive improvement
Prediction 4 failing in the other direction: later boldness, transplanted, beats generation 0 and keeps rising.

## What we already know
Search methods that adjust their own step size are decades old (self-adaptive evolution strategies), and so is the tendency of step sizes to shrink as a search settles. We have not done a literature search, and we claim nothing new about the mechanism. Our purpose is to check the **measurement**: can a test like E021's tell a better solver from a better improver?

## What the pilot changed
Our first world had almost no room to improve, so selection made things worse. We changed the starting settings, the spread of steepness and the number of guesses until a better method was clearly possible: start 1.15, best general method we found 2.46, best with facts 2.84. Pilots used seeds 1, 900 to 903, and are not in the results. Seed 1 was used for a different, discarded world.

## Weak points
One toy world. Boldness is a single number, so this is the smallest possible "improver of improvers". Random drift also changes boldness, so we report it beside Self.
