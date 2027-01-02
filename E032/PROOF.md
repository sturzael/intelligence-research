# Sorting by rotations of k consecutive cards: the exact diameter for every k and all large n

**Setting.** An arrangement of n cards 0,…,n−1 is a list. A move takes k consecutive cards and rotates them by one place, left or right:
one card (the *jumper*) passes m = k−1 neighbours. In group terms: the generators are the cycles (i, i+1, …, i+k−1)^{±1}, no wrap-around.
They generate S_n for even k and A_n for odd k (n ≥ k+1). D_k(n) is the diameter of the Cayley graph. Write C = n(n−1)/2.

**Theorem.** For every k ≥ 3 there is n₀(k) such that for all n ≥ n₀(k)

  **D_k(n) = ⌈(C−1)/(k−1)⌉ + [k even] = ⌊n(n−1)/(2(k−1))⌋ + [C mod (k−1) ≥ 2] + [k even].**

The right side is a lower bound for every n ≥ k+1. (k = 2 would give C, which is the bubble-sort diameter.) The correction term depends only on
n mod (k−1) for even k and n mod 2(k−1) for odd k. So the conjectured shape "⌊n(n−1)/(2(k−1))⌋ + Q(n), Q periodic with these periods" is true
for all large n, and Q is known. The threshold "n ≥ 2k" is **false for k = 7** (section 7).

*Status.* Everything in sections 1–6 is checked by Lean 4.24 (no Mathlib, no `sorry`, no `native_decide`; axioms propext, Classical.choice,
Quot.sound): `Win.diameter`, `Win.diameter_cayley`. n₀(k) is not made explicit. Section 7 is by computer search, not in Lean.

**Words.** inv = number of inversions, noninv = C − inv. A move changes inv by at most m, and by m mod 2. For N moves from l to l′ the *waste* is
mN − inv(l) + inv(l′) ≥ 0, which is twice the number of wrong crossings. Zero waste: every move repairs m inversions. A card jumps over mq cards
in q moves, and this is waste-free if all those pairs were inverted.

## 1. Lower bound (`lower_bound`, every n ≥ 2)
Let E = ⌈(C−1)/m⌉. The reversal has C inversions, the reversal with two neighbours exchanged has C−1. N moves sort l only if mN ≥ inv(l) and
mN ≡ inv(l) (mod 2). Since C−1 > m(E−1), both arrangements need at least E moves.
* m even (k odd): exactly one of the two has an even number of inversions, so lies in A_n. It needs ≥ E moves.
* m odd (k even): N ≡ inv(l). C and C−1 have different parities, so one of the two cannot use exactly E moves and needs ≥ E+1. ∎

## 2. Removing a clean run (`rev2m`, `strip_sorts`, `strip_cost`)
A *clean run* is a block V of 2m consecutive cards, none of which is in a noninversion of l. So l = A V B with A > V > B and V decreasing.

**2m cards can be reversed in 2m−1 moves.** Write the block as p₁…p_m c t_{m−1}…t₁. Repeat: the first p jumps right over m cards, the last t
jumps left over m cards. After i rounds the block is p_{i+1}…p_m · t₁…t_i · c · p_i…p₁ · t_{m−1}…t_{i+1}. Each jump passes exactly m cards. After m−1 rounds
the last p jumps. (m(2m−1) inversions, 2m−1 moves: no waste.)

**Strip lemma.** If A B can be sorted in N moves, then A V B can be sorted in N + 2|A| + 2|B| + 2m − 1 moves, and the extra is exactly (inversions
involving V)/m. *Proof.* Reverse V. Each card of B jumps over V in 2 moves: A B V′. Sort A B in the first n−2m places: B* A* V′. Each card of A* jumps
over V′ in 2 moves, the largest first: B* V′ A*. ∎  (m(2(n−2m)+2m−1) = C(n,2) − C(n−2m,2).)

## 3. Peeling the top card without waste (`pass`, `perfect_peel`)
Let x be the largest card, l = P x S, d = |S|. Jumping alone, x ends up r = d mod m places short. *Adjustment:* call y in S *good* if it is smaller than the
m−1 cards before it. Let x jump until fewer than m cards separate it from y. Then y jumps left over x and those m−1 cards. No waste, and the
number of cards still after x drops by 1 mod m. With r good cards, taken from left to right, x reaches the end with zero waste.
The other cards gain at most (m−1)r ≤ m² noninversions.

**Good cards are common** (`chain`, `ninv_not_good`). If a list of length L has no good card, each card from the m-th on has a smaller one among the m−1
before it. Follow this backwards: the card at place i has at least ⌊i/(m−1)⌋ smaller cards before it. So noninv ≥ (C(L,2) − mL)/m, quadratic in L.
Cut S into pieces of length L = 8cm+2m+1: each piece without a good card has at least 4cL noninversions. If noninv(l) ≤ c·n, |P| ≤ |S| and
n ≥ 4L(m+1)+4L+8, then at least r pieces have good cards, and l can be peeled without waste.

## 4. Linearly many noninversions: far from extremal (`sparse`)
**Claim.** There is N₁(m) such that n ≥ N₁ and 4m(noninv(l)+1) ≥ n imply that l can be sorted in ≤ C/m moves.

*Crude sorting* (`crude_all`). Any card can be brought to the end with waste ≤ 2m² (jump, then ≤ m−1 single steps). When m+2 cards are left, a bounded number
G of moves finishes: a b c T x → b c a T x in 4 moves for |T| = m−2, so 3-cycles of neighbours are available, and one move changes the parity if m is odd.
Total waste ≤ 2m²n + mG. So the claim holds if noninv(l) ≥ 2m²n + mG.

Otherwise noninv(l) = O(n). Peel top cards from n down to ⌊n/D⌋ cards, D = 16m³. All along noninv stays ≤ c·(number of cards left), for a constant c.
If x is in the left half, peel without waste. If it is in the right half, peel crudely: waste ≤ 2m², but at least (cards left)/2 noninversions go away
with x. Noninversions are supplied only by the start and by ≤ m² per peeling, O(n) in all. So crude peelings happen O(1) times, with O(1)
total waste. Sort the last n/D cards crudely: waste ≤ 2m²n/D + O(1) = n/(8m) + O(1). Total waste ≤ n/(8m) + O(1) ≤ n/(4m) − 1 ≤ noninv(l) for large n,
so the number of moves is ≤ (inv + noninv)/m = C/m. ∎

## 5. Near reversals (`near0`, `near1`, `near2`)
**Theorem B.** For every c there is s such that: if l = A Z B, A > Z > B, Z decreasing, |A|+|B| ≤ c, |Z| ≥ s and m | inv(l), then l can be sorted without waste.

*Proof.* Move the last m cards of Z to B. Call the h ≥ m cards of B *low* and the cards of A Z *fillers*: each low card is smaller than each filler.
1. *Spread.* The low cards jump left, one after the other, until they stand far apart in Z. No waste.
2. *A pass.* Let x be the largest filler, left of all low cards, with d cards after it. Choose any set of d mod m low cards. x travels to the end. When x comes
   close to a low card b: if b is chosen, b jumps left over x and m−1 fillers; if not, x jumps over b and m−1 fillers. No waste, since 
   x jumps only over m cards at a time and each chosen b takes one card off. The fillers keep their order.
   Let c_b be the number of larger cards before b, counted after the low cards before it have gone. c_b drops by m if b is chosen and by 1 if not.
3. *Peel* all of A this way, then the first T cards of Z. For T consecutive passes d goes down by 1 each time, so every m-th pass has d mod m = 1. In such a pass the
   one chosen card is free. All other passes: choose the first d mod m low cards. With T ≥ m²h there are enough free passes to make c_b ≡ 0 (mod m) for
   all low cards b but one. For the last one it then holds as well: the total number of inversions stays ≡ 0 mod m (no waste), and it is inv(Z′) + Σ c_b,
   where inv(Z′) ≡ 0 if the rest Z′ of Z has length ≡ 0 mod 2m. Choose T so that it does.
4. *Exit.* From left to right, each low card jumps left to its place among the low cards already collected, over c_b ≡ 0 cards. No waste.
5. Z′ is a union of clean runs of 2m cards: section 2. ∎

**General residues** (`near1`). Choose 0 ≤ j < m with m | inv(l) + 2j; for even m, inv(l) is even and j ≤ (m−2)/2 is possible. In the first m+j cards Y X of Z (|Y| = m, |X| = j)
let the cards of X jump over Y: X Y. Then the (m−j+1)-st card of Y jumps left over m−j larger and j smaller cards. This move has j wrong crossings. Now Theorem B applies.
So l can be sorted in exactly (inv(l)+2j)/m moves.

**Bounded noninversions** (`near2`). If noninv(l) ≤ K and n is large, the same holds. At most 2K cards are in noninversions, so there is a clean run Z of any
prescribed length. As long as A or B has ≥ (2K+1)·2m cards, it contains a clean run of 2m cards; strip it (section 2). Then |A|+|B| ≤ c(K).

## 6. Upper bound (`reduce`, `upper`)
Strip clean runs from l while possible and while ≥ N₁ cards are left. At the end
* fewer than N₁ cards are left. Strips do not change noninv, so noninv(l) ≤ C(N₁,2) =: K; or
* no clean run exists. Then every block of 2m consecutive cards contains a card in a noninversion, hence n′ ≤ 2m(2·noninv+1) ≤ 4m(noninv+1), and section 4 gives ≤ C(n′,2)/m moves.
  The strips cost (C(n,2) − C(n′,2))/m. Total ≤ C/m, so ≤ ⌊C/m⌋ ≤ E.

In the first case section 5 gives N = (inv(l)+2j)/m. m even: mN ≤ C + m − 2 = (C−1) + (m−1), so N ≤ E. m odd: mN ≤ C + 2m − 2 = (C−1) + (2m−1), so N ≤ E+1. ∎

(So for large n an arrangement with boundedly many noninversions has distance exactly the least N with mN ≥ inv and mN ≡ inv mod 2.)

## 7. Small n: computations
Complete breadth-first search (`check/bfs.cpp`). Bold: differs from the formula.

| n | k=3 | k=4 | k=5 | k=6 | k=7 | k=8 | k=9 |
|---|---|---|---|---|---|---|---|
| 4 | 3 | | | | | | |
| 5 | 5 | **7** | | | | | |
| 6 | 7 | 6 | **9** | | | | |
| 7 | 10 | 8 | **8** | **13** | | | |
| 8 | 14 | 10 | **8** | **12** | **16** | | |
| 9 | 18 | 13 | 9 | **12** | **13** | **21** | |
| 10 | 22 | 16 | 11 | **12** | **12** | **17** | **25** |
| 11 | 27 | 19 | 14 | **13** | **12** | **15** | **18** |
| 12 | | | 17 | 14 | **13** | **16** | |

The formula holds from n = 4, 6, 9, 12 on for k = 3, 4, 5, 6, as far as computed.

**k = 7, n = 14 = 2k.** The arrangement 13 12 11 4 3 8 7 6 5 10 9 2 0 1 (70 inversions) cannot be sorted in 15 moves, so D₇(14) ≥ 16. The formula gives 15.
If ⌊n(n−1)/12⌋ + Q(n) with Q of period 12 held from n = 14 on, D₇(14+12j) would exceed the formula for every j, against the theorem. So for k = 7 the
periodic regime starts after n = 2k. Checked by two programs: `check/mitm.cpp` (hash table, inversion bound) and `check/verify14.cpp`
(no pruning, different encoding: all 59,367,388 arrangements within 7 moves of the identity, and all within 8 moves of the given one). Both programs reproduce the known distances 13 for k = 7, n = 12,
and the second finds 15 for a control arrangement. A second example, also checked by both: 13 12 11 5 4 8 7 6 10 9 3 1 2 0.

## 8. Not proved
* No explicit n₀(k). The proof gives one in principle, but a very large one.
* That the formula holds for all n ≥ 4 (k=3), n ≥ 9 (k=5), n ≥ 12 (k=6) is computed only up to n = 11, 12, 12. (k = 4, n ≥ 6 is proved separately in ../cycles.)
* The exact value of D₇(14).

## 9. Statement in the text ↔ Lean
| Text | File: name |
|---|---|
| moves, jumps, reversing 2m cards | Defs: `Move`, `Reach`, `jumpR`, `jumpL`, `rev2m` |
| inversions | Inv: `inv`, `ninv`, `reach_inv` |
| crude sorting, generated group | Gen: `word3`, `gen`, `crude_all`; Main: `sortable_iff` |
| section 3, 4 | Peel: `pass`, `perfect_peel`, `loop`, `sparse` |
| clean runs | Strip: `exists_clean`, `strip_sorts` |
| section 5 | Near1: `pass_low`; Near2: `flags`, `exit`, `inv_st`; Near3: `near0`, `near1`; Main: `near2` |
| result | Main: `lower_bound`, `upper`, `diameter`, `U_eq`, `period`; Cayley: `diameter_cayley`, `all_words` |
