# Why d + 1 machines are enough

The proof in plain words. Lean has checked every step. The names in brackets are the theorems in [`lean/`](lean/).

Take an algorithm that goes wrong with n machines. We rebuild a failure with d + 1 machines. Call the two systems *large* and *small*.

## Two facts about counting

Write slot(a) for d·a/n, rounded up.

1. **A group can shrink and still pass the same thresholds.** In the large system, a machines are more than k/d of all exactly when slot(a) is more than k. In the small one, any k + 1 machines are more than k/d of all. So slot(a) small machines can stand in for a large ones. [`lt_slot`, `small`]
2. **Two groups always fit.** If they share no machine, slot(a) + slot(b) is less than d(a + b)/n + 2, which is at most d + 2. So it is at most d + 1. [`two_fit`]

Three groups may not fit, and that is the whole difficulty. In any round some machines say 0, some say 1 and some may have nothing to say.

## One chain of rounds

In each round the machines send one field and fill the next. Say a small field *represents* a large one if every vote held by a large machines is held by at least slot(a) small ones.

- **At most two of the three kinds of vote occur.** Then a representing field exists, by fact 2. Any small machine can then copy what any large machine wrote, by hearing the rounded share of what that machine heard. [`copy`]
- **All three kinds occur.** Then it may be impossible to represent the field, but the small system is freer: it can produce every field that has no blanks. [`round_reach`]

One of these two holds after every round. So the small system can keep up to the end of the chain. [`Path.reach`]

## The fork

A phase starts from the inputs and ends by writing new inputs, decisions or both. So somewhere the chain splits. If one round fills both fields, they come from the same messages and can't be chosen freely. This is the hard part, and most of the Lean files are about it. The result, for one phase that starts from represented inputs:

- **If a large machine decides v,** a small one can decide v too, and the new inputs are represented again. [`phase_wants`]
- **If a large machine stays undecided,** the small system can do at least one of three things. [`phase_stays`]
  1. Keep up: machine 0 stays undecided and the new inputs are represented again.
  2. Decide both values at once.
  3. Set a *trap*: all new inputs become v, and it can choose whether somebody decides the other value or machine 0 stays undecided.

## Whole runs

**Two decisions differ in the large system.** Follow it phase by phase, and decide 0 where it decides 0 and 1 where it decides 1. So two decisions differ in the small system. [`agreement_cutoff`]

**A large machine waits for ever.** Follow it with machine 0 undecided. If that always works, machine 0 waits for ever. If both values get decided at once, the small system disagrees. That leaves the trap, where all inputs are now v:

- If somebody can decide in a later phase, that decision is v. So let the other value be decided now: the small system disagrees.
- If nobody ever decides later, let machine 0 stay undecided now: it waits for ever. [`waiting_cutoff`]

So every failure of a large system gives a failure with d + 1 machines, **but not always the same kind of failure.** That is why it pays to check both properties together. [`cutoff`]

## Why fewer machines are not enough

**With d machines you can miss everything** [`strict_exactly`]. Let everybody hear more than (d − 1)/d of all machines in every round. Odd rounds: if you heard only one value, decide it. Even rounds: take the smallest value you heard as your new input. With up to d machines the promise means that everybody hears everybody, and the algorithm works. From d + 1 machines on, one message can get lost, and both properties fail.

**Termination alone needs 2d + 1** [`cycle_exactly`]. If everybody hears more than (d − 1)/d, it misses fewer than n/d machines. That is at most one machine up to n = 2d, and can be two from 2d + 1 on. The example `cycle` can wait for ever only if everybody can miss two machines, one that says 0 and one that says 1. With d + 1 machines it does not wait for ever, but two machines can decide differently. So checking both properties still catches it.

**Termination alone, without that kind of round** [`hangs_iff`]. `cycle` has a round that uses "smallest" for one field and "only value" for another. If an algorithm has no such round, whether somebody can wait for ever can be read straight off its text. Start with both values among the inputs and follow the votes from round to round. Either every machine can still have its own vote, or all have the same one, or the votes can get lost. Runs of every size obey this [`waits_of_hangs`]. And above d machines, each machine can miss one message of its choice, whatever the network promises. That is enough to build a run in which nobody ever decides [`hangs_of_waits`]. So above d, the number of machines makes no difference [`hangs_alike`].

## What is theirs

The 2017 paper compares a large and a small system in the same way: a group counts only through the thresholds it passes, and the inputs are compared on the two values alone. Its thesis explains 2d + 1 as the smallest number into which three groups always fit. For two groups the same sum gives d + 1. What we add is that two groups are enough, once agreement and termination are checked together.
