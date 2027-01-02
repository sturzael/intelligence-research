# d+1 machines are enough, also with leaders and timestamps (so for Paxos)

## What we want
In `base/Leaders.lean` (the model, fixed unless the reviewer finds a fault) everything is defined. N = d+1 is the small system, n the large one.

```lean
theorem led_cutoff (hd : 0 < d) (legal : LedLegal d stamped A) (h : LedSolves d (d + 1) stamped A) (n : Nat) (hn : 0 < n)
    (big : d ≤ n ∨ ∀ t, (A t).light false) : LedSolves d n stamped A
```
from two parts:
* `led_agreement_cutoff`: `LedDisagrees d n → LedDisagrees d (d+1)`
* `led_waiting_cutoff`: `LedHangs d n → LedHangs d (d+1) ∨ LedDisagrees d (d+1)`

`big` cannot be dropped: with n < d one vote can be more than 1/d of all, so what a `conv` round leaves with the leader passes a guard that it never passes in larger systems.

## What we have
* `base/*.lean`: the finished proof for the basic language (no leaders, no timestamps), 2,488 lines, builds with `./build.sh` in 15 s. Read `Model, Base, Words`, then the statements of the rest. Its lemmas about single rounds, counting and sampling can be imported as they are.
* `SCRATCH/cut/extend/argument.txt`: a handwritten proof for the full language (also with randomness, which we leave out). `semantics.txt` there lists the rules. Programs there checked its one-phase lemmas for d ≤ 3. Nobody has reviewed it.
* `SCRATCH/cut/extend/naive_ext.py`: a slow simulator written straight from the thesis.

## The plan (by the coordinator; treat every step as a claim to test by program before proving it)

**Counting.** slot(a) = ⌈d·a/n⌉. Two disjoint groups always fit: slot(a) + slot(b) ≤ N. Three may not. slot(1) = 1 if n ≥ d.

**Fields.** `Filled`, `Mixed` (both values occur), `Single` (at most one value occurs), `Exact`, `Rich`, `Start` are in `Words.lean`. `only l u` = the field with vote u at machine l and blanks elsewhere. "Three kinds" = 0, 1 and blank all occur.

### 1. One line on its own
Let R be the set of small fields that can be reached at some point of a line while the large system holds y. Say that R **follows** y if one of these holds (l, l' are the leaders):
* free: every Filled y' is in R, and if y has a blank then the all-blank field is in R
* copy: Single y, and every y' made of votes that occur in y is in R
* lead: y = only l u, and only l' u is in R

Claim: every kind of round keeps this. From `free` choose a Rich field (if a `cast` round comes next, with y l at the leader l'), or all blanks if y l = none or the large leader of a `conv` round ends blank because of blanks, or an Exact copy if y is Filled. From `copy` choose an Exact copy in which l' copies l. From `lead` a positive share needs slot(1) = 1, a share of 0 does not.
Consequences at the end of a line, if some large machine ends with the vote u (0, 1 or blank): **all small machines can end with u.** So: a decision v can be reached by all (this also gives "both values in one phase"), and **Q: if one large machine stays undecided, all small ones can** (whatever happens to the inputs).

### 2. Dead and live
A line is `light` if every round right after a `conv` round has share 0. If n ≥ d, a line that is not light delivers nothing, for any sent field: one vote is not more than 1/d. So `light` = can deliver something.
Call inputs **mostly w** if at least d small machines hold w (with timestamps: some group of d machines has w as its latest value).
* Calm: from inputs mostly w, every phase can be run so that the inputs stay mostly w and nobody decides !w.
* Live: if in any system with n ≥ d (or light) somebody can decide something in phase t, then from small inputs mostly w all can decide w in phase t. (First round: hear exactly d machines with w, or let one of them lead. Afterwards there is no other value.)

### 3. Inputs
Large inputs e are **represented** by small ones e': without timestamps num e' v ≥ slot(num e v) for both v (`Fits (full e) (full e')`); with timestamps: for every large group S whose latest value is v there is a small group of slot(|S|) machines whose latest value is v.
* At the start a representing e' exists.
* If i ends in `free`, any Filled i' can be written. Plain: choose new inputs that represent. Timestamps: let one machine write 0 and d write 1. A tie gives 0, so then groups of up to N machines have latest value 0 and groups of up to d have latest value 1, and that represents everything.
* If i ends in `copy`, choose whom to copy (`sample_keep`). With timestamps: if only b is written, by u ≥ 1 machines, a large group with latest value !b has at most min(old size, n − u) machines. Take a small group with latest value !b of the right size and let machines outside it write: there is room, as two groups fit.
* Reading: whatever one large machine can get from its inputs in one round (as a pair, for two guards), a small machine can get from represented inputs, except in the `Corner` (which cannot occur with timestamps, since the latest value is unique).

### 4. Both lines together (the hard part)
OUT v means: some small machine decides v and the new small inputs are mostly !v. For one phase from represented inputs:
* **DEC**: if some large machine decides v, then the small system can [decide v and represent the new inputs] or OUT v.
* **STAY**: if some large machine p decides nothing in the phase, then the small system can [leave machine 0 undecided and represent the new inputs], or decide both values, or OUT v for some v.

Types of a line P that follows the fork: *missing*; *dead* (not light); *stoppable* (has an `all` guard that no leader round precedes; the guard of a first leader round counts); *open* otherwise. Open with or without a leader round makes a difference.
What a live line can do from a small field y':
* P1. From at least d votes w (and w at l' if it starts with `cast`): deliver w to all. An open line can already do it from one w if at least d machines are not blank (and w is at l' if it starts with `cast`).
* P2. Stoppable, y' Mixed: deliver nothing at all. Every line: from all blanks nothing.
* P3. From Exact copies (l' copies l if it starts with `cast`): follow as in 1. From a Rich y' (again with the right vote at l'): follow, if the large line delivers something. If the large line delivers nothing: stoppable lines deliver nothing (P2), open lines without a leader round can write any Filled field (so also the old inputs), open lines **with** a leader round cannot do either, but can deliver any value to all (P1).
* P4. If v arrives in the large system from z, it arrives in the small one from every z' with at least slot(num z v) votes v and at least slot(number of values in z) values (and with v at l' if the line starts with `cast`).

Fork round `all`, every pair of votes that some large machine could take can be taken by any small machine (this is `Copies`). One guard is looser: where it writes nothing the other writes nothing, and where the stricter one writes v, the pair (v, v) is available.
Let a be the line to the inputs (from y), b the line to the decisions (from z).
* If a or b is dead, the other line is followed on its own.
* If a and b both start with `cast`, only the leader's pair counts: l' copies l, then both lines are followed on their own.
* *Trouble a*: a is open with a leader round, y has three kinds, the large system writes no input. If the pair (blank, blank) is available, all take it. If not, the guard of z is the looser one, z is Filled, and (0,0), (1,1) are available: d machines take (w,w) and one takes (!w,!w). Then a delivers !w and b delivers w: OUT w.
* *b open with a leader round, z Mixed, STAY*: if some pair (w, some value) is available while !w occurs in z: d machines take it, one takes a pair with !w in z. Then a delivers w, b delivers !w: OUT !w. Otherwise nothing is ever written in y, all small machines may take (blank, ·), and b is followed on its own.
* *DEC in trouble a*: if (!v, v) is available, all take it: OUT v. Otherwise one machine takes (!v, ·) and d take (v, v): OUT v. If b starts with `cast`, l' must be one of the d. If a starts with `cast`, l' must be the one.
* In all other cases the argument of the basic language works (`Wants.lean`, `StaysCopy.lean`, `Stays.lean`), with l' copying l where a line starts with `cast`. The trap there (`(const v, const !v)` is available) is an OUT.
* **Why rule R7 is needed.** In STAY machine 0 has to stay undecided. If the fork itself decides (b missing) and a starts with `cast`, then l' must hold y l. If l' is forced to be machine 0 (the only one with the leader's input), both demands can collide. R7 forbids this combination. So at most one small machine has a prescribed partner at any time: l' copies l, or machine 0 copies p, never both.

Source field of the fork (or of two separate lines, `apart`): if it is Filled or Single, take an Exact copy. If it has three kinds, the small field is free (anything Filled, or all blanks). STAY with nothing written: all blanks, done. Otherwise use Rich fields, guards (any, any), (any, all), (all, any), (all, all) as in `argument.txt` 5b to 5e, with the same four types of lines.
Fork round `cast`: y = z, both Single. Every small machine may copy any large one. Fork round `conv`: only the leader's pair counts. If l' can get the same pair, both lines are followed on their own. It cannot only if the source has three kinds, both guards are `any` with shares 0 and c, c is promised, and the stricter one fails: then l' takes (!v, v), OUT v.

### 5. Runs
Like `Cutoff.lean`. Agreement: follow the large run up to the first of the two decisions, DEC there. If it gives OUT v, stay mostly !v (Calm) until the phase of the other decision and decide !v there (Live). Otherwise go on following, DEC again.
Waiting: follow with STAY. If it ever gives OUT v in phase k: if in some later phase somebody in a small system can decide at all, reach it calmly and decide !v there: disagreement. If not, use Q in phase k, and nobody ever decides later.
