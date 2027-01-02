# Sorting by rotations of four consecutive cards: the diameter is ⌊n(n−1)/6⌋ + 1

**Setting.** An arrangement of n cards 0, …, n−1 is a list. A move picks four consecutive entries w x y z and
replaces them by x y z w (left rotation) or z w x y (right rotation). In group terms the moves are the 4-cycles
(i, i+1, i+2, i+3), 0 ≤ i ≤ n−4, and their inverses, with no wrap-around. Write T(n) = ⌊n(n−1)/6⌋ + 1.

**Theorem.** For every n ≥ 6, each arrangement can be sorted in at most T(n) moves, and some arrangement needs T(n).

Since moves commute with renaming cards, sorting every arrangement within T(n) is the same as joining any two
arrangements within T(n). So T(n) is the diameter of the Cayley graph. The formula is false for n = 4 (only 4 of 24
arrangements can be sorted) and n = 5 (the diameter is 7, the formula gives 4).

## 1. Lower bound (valid for all n ≥ 2)

An inversion is a pair of cards in the wrong order; let I be their number. A rotation carries one card past three
others and changes the order of exactly those three pairs. So I changes by +3, +1, −1 or −3. Hence, if k moves sort
an arrangement with I inversions, then **3k ≥ I** and **k ≡ I (mod 2)**.

Let C = n(n−1)/2 and m = ⌊C/3⌋ = ⌊n(n−1)/6⌋. We want an arrangement that needs at least m+1 moves.

* *C is not a multiple of 3.* (This happens when n ≡ 2 mod 3, where C = 3m+1.) The reversal has C > 3m inversions,
  so k > m.
* *C = 3m.* (n ≡ 0 or 1 mod 3.) Take n−1, n−2, …, 2, 0, 1: the reversal with its last two cards exchanged. It has
  3m−1 inversions, so 3k ≥ 3m−1, that is k ≥ m. But k ≡ 3m−1 ≡ m−1 (mod 2), so k ≠ m. Hence k ≥ m+1.

No finer split on n (mod 12, say) is needed: the parity step uses only 3m−1 ≢ m (mod 2). ∎

## 2. The routing lemma

**Lemma.** Let n ≥ 6, and let a, b, c be three different cards in a list of length n. In at most n−2 moves they can be
brought to the last three places, in the order a, b, c, unless the list starts with c, b, a; then n−1 moves suffice.

*Proof.* Induction on n. Call a, b, c the tokens.

*n = 6.* There are 120 position patterns. 119 need at most 4 moves and the pattern c b a _ _ _ needs 5 (finite check).

*n ≥ 7, assuming the lemma for n−1.*

1. **The first place holds no token.** Use the lemma on the last n−1 places. It costs at most (n−1)−1 = n−2,
   exceptional pattern included.
2. **The last place holds no token.** Use the lemma on the first n−1 places; the list now ends a b c y. One right
   rotation makes this y a b c. The cost is (n−1)−2+1 = n−2, or (n−1)−1+1 = n−1 if the list starts with c b a.
   This is the only place where the exception survives.
3. **Both end places hold a token.** Say the first is P, the last is Q, and the third token R is in between. The list
   is P p q r … Q; since n ≥ 7, Q is not among p, q, r.
   * If R = p, rotate the first window right: r P R q … Q.
   * If R ≠ p, rotate it left: p q r P … Q.

   Now the first place holds no token. The remaining n−1 places do not begin with three tokens, because Q is still
   last and is not among the three. So they are not the exceptional pattern, and the lemma costs (n−1)−2. Total n−2. ∎

Reading lists from right to left turns moves into moves. So the lemma also brings three cards to the *first* three
places, in order a, b, c, in n−2 moves, unless the list *ends* with c, b, a.

## 3. Upper bound

Two identities: T(n) = T(n−3) + (n−2) and T(n) = T(n−6) + (2n−7), because
C(n,2) − C(n−3,2) = 3(n−2) and C(n,2) − C(n−6,2) = 3(2n−7).

Strong induction on n.

**n = 6.** Finite check: all 720 arrangements are within T(6) = 6.

**n = 7** (T = 8). If card 6 can go to the last place, or card 0 to the first place, in 2 moves, then the other six
cards take at most 6 more. Card 6 fails only from place 1 (counting from 0), card 0 only from place 5. This leaves
5! = 120 arrangements, each sorted by an explicit word of at most 8 moves.

**n = 8** (T = 10). If 4 moves bring {6,7} to the end, or 0 to the start and 7 to the end, or {0,1} to the start, then
at most 6 more suffice. This leaves 216 arrangements, each sorted by an explicit word of at most 10 moves.

**n ≥ 9.**

* *The list does not start with n−1, n−2, n−3.* The lemma brings n−3, n−2, n−1 home in n−2 moves. The first n−3
  places then hold 0, …, n−4, which take at most T(n−3) moves (n−3 ≥ 6). Total T(n).
* *The list does not end with 2, 1, 0.* The same from the other side, with cards 0, 1, 2.
* *Both fail.* The list is n−1, n−2, n−3, σ, 2, 1, 0 with |σ| = n−6.
  * *n = 9, 10, 11.* 6 + 24 + 120 arrangements, each sorted by an explicit word of at most 13, 16, 19 moves.
  * *n ≥ 12.* A block of three passes one card in one move: x y z s → s x y z. So n−6 moves give
    σ, n−1, n−2, n−3, 2, 1, 0. Five moves reverse the last six cards (finite check). Another n−6 moves take 0, 1, 2
    back past σ. The list is now 0, 1, 2, σ, n−3, n−2, n−1 after 2(n−6)+5 = 2n−7 moves. σ is an arrangement of
    3, …, n−4 and takes at most T(n−6) moves (n−6 ≥ 6). Total T(n). ∎

## 4. What is checked by what

| Claim | Lean | Separate program |
|---|---|---|
| whole theorem, every n ≥ 6 | `diameter`, `diameter_cayley` | search of all of S_n for n = 6…11 (`check/bfs.cpp`) |
| lower bound, every n ≥ 2 | `lower` | witness checked for n = 2…59, true distance for n = 6, 7, 8 |
| routing lemma | `route` | exact maxima for n = 6…18 (`check/verify.py`); n−2 and n−1 are attained |
| bases and the 120, 216, 6, 24, 120 words | `check6` … `check11` (kernel replay) | same counts in `check/verify.py` |
| 2n−7 for the doubly bad block | `doubly_bad` | n = 6…12 |

The words come from `check/gen.py` and `check/words.cpp`. They are not trusted: the Lean kernel replays each one.
