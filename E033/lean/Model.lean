/-
The core language of Balasubramanian and Walukiewicz, "Characterizing consensus in the Heard-Of model" (CONCUR 2020, arXiv 2004.09621), Section 2.
No timestamps, no coordinators. Inputs are natural numbers (any number of different values). All shares are written over one common `d`.
Lean 4.24.0, no Mathlib.
-/
namespace Wide

/-- What a machine holds in one field: a value, or nothing (the paper's `?`). -/
abbrev Vote := Option Nat

/-- How many of the `n` machines satisfy `P`. -/
def count {n : Nat} (P : Fin n → Bool) : Nat := (List.finRange n).countP P

/-- The smallest value heard, or the smallest of the most frequent values heard. -/
inductive Op | min | smor
  deriving DecidableEq

/-- One round. `uni = some k`: "if I heard exactly one value, and more than k/d of all machines sent it, take it".
`mult` is a list of lines `(k, op)`: "if I heard several values, from more than k/d of all machines, take `op` of them". The first line that fits counts. -/
structure Rule where
  uni : Option Nat
  mult : List (Nat × Op)
  deriving DecidableEq

/-- `S` is the set of machines heard, `x` the field that was sent. -/
def hears {n : Nat} (x : Fin n → Vote) (S : Fin n → Bool) (v : Nat) : Prop := ∃ q, S q = true ∧ x q = some v
/-- How often `v` was heard. -/
def times {n : Nat} (x : Fin n → Vote) (S : Fin n → Bool) (v : Nat) : Nat := count fun q => S q && x q == some v
/-- How many values were heard, with repetitions. Blanks do not count. -/
def size {n : Nat} (x : Fin n → Vote) (S : Fin n → Bool) : Nat := count fun q => S q && (x q).isSome

def Op.is {n : Nat} (x : Fin n → Vote) (S : Fin n → Bool) (v : Nat) : Op → Prop
  | .min => hears x S v ∧ ∀ w, hears x S w → v ≤ w
  | .smor => hears x S v ∧ ∀ w, hears x S w → times x S w < times x S v ∨ (times x S w = times x S v ∧ v ≤ w)

/-- The first line of `mult` whose share is passed when `s` values were heard. -/
def Rule.pick (d n : Nat) (R : Rule) (s : Nat) : Option Op := (R.mult.find? fun l => l.1 * n < d * s).map (·.2)

/-- The round makes a machine take the value `v`. -/
def Rule.takes (d : Nat) {n : Nat} (R : Rule) (x : Fin n → Vote) (S : Fin n → Bool) (v : Nat) : Prop :=
  (hears x S v ∧ (∀ w, hears x S w → w = v) ∧ ∃ k, R.uni = some k ∧ k * n < d * size x S) ∨
  ((∃ w w', hears x S w ∧ hears x S w' ∧ w ≠ w') ∧ ∃ o, R.pick d n (size x S) = some o ∧ o.is x S v)

/-- What a machine writes: the value it takes, or nothing if no line fits. -/
def Rule.gives (d : Nat) {n : Nat} (R : Rule) (x : Fin n → Vote) (S : Fin n → Bool) : Vote → Prop
  | some v => R.takes d x S v
  | none => ∀ v, ¬ R.takes d x S v

/-- What the network promises in one round. `hear = some k`: everybody hears more than k/d of all machines, blanks included. `same`: all hear the same machines. -/
structure Net where
  hear : Option Nat
  same : Bool
  deriving DecidableEq

/-- `S p q`: machine `p` hears machine `q`. -/
def Net.ok (d : Nat) {n : Nat} (w : Net) (S : Fin n → Fin n → Bool) : Prop :=
  (∀ k, w.hear = some k → ∀ p, k * n < d * count (S p)) ∧ (w.same = true → ∀ p q, S p = S q)

/-- An algorithm with its network promise. A phase has `r` rounds, numbered 0 ... r-1, and is repeated for ever. After the first `ir` rounds the field becomes the new input
(where it is not blank). After the last round it is the decision. `always` is promised in every phase.
`special 0`, ..., `special (k-1)` are promised once each, in this order, at unknown times. -/
structure Alg where
  r : Nat
  ir : Nat
  rule : Nat → Rule
  always : Nat → Net
  k : Nat
  special : Nat → Nat → Net

/-- A run with `n` machines. `field t i p` is what machine `p` holds after `i` rounds of phase `t`. -/
structure Run (d n : Nat) (A : Alg) where
  input : Nat → Fin n → Nat
  field : Nat → Nat → Fin n → Vote
  heard : Nat → Nat → Fin n → Fin n → Bool
  start : ∀ t p, field t 0 p = some (input t p)
  step : ∀ t i p, i < A.r → (A.rule i).gives d (field t i) (heard t i p) (field t (i + 1) p)
  next : ∀ t p, input (t + 1) p = (field t A.ir p).getD (input t p)

def Run.keeps {d n : Nat} {A : Alg} (R : Run d n A) (w : Nat → Net) (t : Nat) : Prop := ∀ i, i < A.r → (w i).ok d (R.heard t i)

/-- The network keeps its promises. `gap = 0`: two special phases may fall together, `gap = 1`: they may not. The paper's formula `F(ψ¹ ∧ F(ψ² ∧ ...))` can be read either way, so we treat both. -/
def Run.fair {d n : Nat} {A : Alg} (gap : Nat) (R : Run d n A) : Prop :=
  (∀ t, R.keeps A.always t) ∧ ∃ τ : Nat → Nat, (∀ i, i < A.k → R.keeps (A.special i) (τ i)) ∧ ∀ i, i + 1 < A.k → τ i + gap ≤ τ (i + 1)

/-- Machine `p` decides `v` in phase `t`. A decision is made once and never changed, so only the first one counts. -/
def Run.decides {d n : Nat} {A : Alg} (R : Run d n A) (p : Fin n) (v : Nat) : Prop := ∃ t, R.field t A.r p = some v ∧ ∀ s, s < t → R.field s A.r p = none

/-- The algorithm solves consensus with `n` machines: in every run no two decisions differ and every machine decides (Definition 1). -/
def Solves (gap d n : Nat) (A : Alg) : Prop := ∀ R : Run d n A, R.fair gap → (∀ p q v w, R.decides p v → R.decides q w → v = w) ∧ ∀ p, ∃ v, R.decides p v

/-- The paper's standing rules. At least two rounds, the input is written once and not in the last round, all shares are below 1, the special phases also keep the promise `always`,
and Proviso 1: `always` never promises `same`, and the round after the new input has no `mult` line. -/
structure Legal (d : Nat) (A : Alg) : Prop where
  ir_pos : 1 ≤ A.ir
  ir_lt : A.ir < A.r
  uni_lt : ∀ i, i < A.r → ∀ k, (A.rule i).uni = some k → k < d
  mult_lt : ∀ i, i < A.r → ∀ l, l ∈ (A.rule i).mult → l.1 < d
  always_lt : ∀ i, i < A.r → ∀ k, (A.always i).hear = some k → k < d
  special_lt : ∀ j, j < A.k → ∀ i, i < A.r → ∀ k, (A.special j i).hear = some k → k < d
  implies : ∀ j, j < A.k → ∀ i, i < A.r → ∀ k, (A.always i).hear = some k → ∃ k', (A.special j i).hear = some k' ∧ k ≤ k'
  always_free : ∀ i, i < A.r → (A.always i).same = false
  no_mult : (A.rule A.ir).mult = []

end Wide
