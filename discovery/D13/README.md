# Exactly how much evidence does a rewrite need?

A left rotation and two right rotations look identical on three tiles.
On four tiles they differ. In [D12](../D12/) that kind of mistake made
1,744 targets disappear from a forward search. We wanted to know when a
single comparison guarantees that no larger ring can expose a mistake.

## Result in Lean

Take **any two programs** of at most d moves each, d ≥ 3. L rotates the
list left, R rotates it right, S swaps its first two tiles. Run both
on one ordered list of n distinct tiles, n ≥ 2. A test is safe if
every pair it accepts has equal outputs on every larger ring.

| What must match | Smallest safe n | For d = 8 |
|---|---:|---:|
| Final ordering alone | 2d + 1 | 17 |
| Final ordering and signed count of L minus R | d | 8 |

Both thresholds are exact for these tests, including every larger n.
They are not lower bounds on other algorithms, number of examples,
memory or time. We place no bound on d beyond d ≥ 3. We have not
established historical priority.

[Cutoff.lean](../Cutoff.lean) is standalone. Run
`lean discovery/Cutoff.lean` from the repository root using Lean 4.24.0.
The statements to inspect are `RingTest.Safe`, `plain_cutoff`,
`counted_cutoff`, `stable_iff` and `index_semantics`. The latter checks
that following a tile through the cursor trace gives the ordinary
rotation and first-pair exchange updates of its index. Agreement means
each labelled tile finishes at the same position. This is equality of
orders because labels are distinct. The formalization does not verify
Python or a neural network.

## Why it works

Imagine an unbounded pointer to the front of the list. L and R move
the pointer. S exchanges the two positions at the pointer and just
ahead of it. Physical addresses wrap around the ring.

* **Reading the counter.** On more than 2d tiles the position at address
  −d is outside either program's exchange region. Its final index reveals
  the signed displacement without ambiguity. With n ≤ 2d, divide a full
  turn between left and right rotations of at most d moves each. They
  agree at n and separate on a larger ring.
* **Knowing the counter.** With equal displacement, the exchange sites
  of both words fit within d consecutive tile positions, except possibly
  for two words with one swap each. Wrapping is injective on that interval.
  Equality there lifts to the integer line and then projects to every
  larger ring. In the exception, one exchange determines its edge on
  at least three positions. The candidate addresses differ by less
  than one full turn, so the two edges agree before wrapping too.
* **Why d−1 is insufficient.** For any n < d, compare S followed by n
  left moves with n left moves followed by S. Even the counters agree.
  The swaps are on different edges at size n+1.

## Independent finite check · Observation

[Protocol and prior work](protocol.md) · [Code](run.py) · [Records](raw.jsonl).
For each n, group all programs of length ≤ d by what the test observes.
Count pairs in each group and the pairs that separate at 2d+2. A group
of c programs contributes c(c−1)/2 pairs. These counts are dependent.

| d | Programs | Plain matches at d | Broke | Matches with counter | Broke |
|---:|---:|---:|---:|---:|---:|
| 3 | 40 | 119 | 68 | 51 | 0 |
| 4 | 121 | 584 | 200 | 384 | 0 |
| 5 | 364 | 3,061 | 397 | 2,664 | 0 |
| 6 | 1,093 | 20,831 | 2,442 | 18,389 | 0 |
| 7 | 3,280 | 132,849 | 5,635 | 127,214 | 0 |
| 8 | 9,841 | 929,667 | 39,412 | 890,255 | 0 |

Each d uses 2d+1 sizes including the reference. At every size the direct
list simulator and an independently coded moving pointer agreed. The
finite comparison is a cross-check. The universal result rests on the proof.
