/-
The voting algorithms of Marić, Sprenger and Basin, "Cutoff Bounds for Consensus Algorithms" (CAV 2017), core language, yes/no inputs.
Lean 4.24.0, no Mathlib.
-/
namespace Machines

/-- What a machine holds in one field: a yes/no value, or nothing. -/
abbrev Vote := Option Bool

/-- How many of the `n` machines satisfy `P`. -/
def count {n : Nat} (P : Fin n → Bool) : Nat := (List.finRange n).countP P

/-- Which of the heard values may be taken: any of them, the smallest, the smallest of the most frequent, or the only one. `false` is smaller than `true`. -/
inductive Pred | any | min | most | all
  deriving DecidableEq

/-- "If I heard values from more than such a share of all machines, take one that `pred` allows." All shares are written over one common `d`.
The share is `k/d`, except for `most`, where it is `2k/d`: as in the paper, half of that share must fit the common `d` too. -/
structure Guard where
  k : Nat
  pred : Pred
  deriving DecidableEq

def Guard.need (G : Guard) : Nat := if G.pred = .most then 2 * G.k else G.k

/-- May a machine that heard `h false` times false and `h true` times true take the value `v`? -/
def Guard.allows (d n : Nat) (G : Guard) (h : Bool → Nat) (v : Bool) : Prop :=
  G.need * n < d * (h false + h true) ∧ match G.pred with
    | .any => 0 < h v
    | .all => h (!v) = 0
    | .min => if v then h false = 0 else 0 < h false
    | .most => if v then h false < h true else h true ≤ h false

/-- What the machine writes: an allowed value, or nothing if none is allowed. -/
def Guard.gives (d n : Nat) (G : Guard) (h : Bool → Nat) : Vote → Prop
  | some v => G.allows d n h v
  | none => ∀ v, ¬ G.allows d n h v

/-- What the network promises in one round. `hear = some c`: every machine hears more than `c/d` of all machines, counting those with nothing to say.
`same`: all machines hear the same machines. With neither, any message can be lost. -/
structure Net where
  hear : Option Nat
  same : Bool
  deriving DecidableEq

/-- `S p q` says that machine `p` hears machine `q`. -/
def Net.ok (d n : Nat) (w : Net) (S : Fin n → Fin n → Bool) : Prop :=
  (∀ c, w.hear = some c → ∀ p, c * n < d * count (S p)) ∧ (w.same = true → ∀ p q, S p = S q)

/-- How often `v` is heard by a machine that hears the machines in `S`, when field `x` is sent. -/
def heard {n : Nat} (x : Fin n → Vote) (S : Fin n → Bool) (v : Bool) : Nat := count fun q => S q && x q == some v

/-- One round. Every machine sends field `x` and fills field `y`. -/
def round (d n : Nat) (w : Net) (G : Guard) (x y : Fin n → Vote) : Prop :=
  ∃ S, w.ok d n S ∧ ∀ p, G.gives d n (heard x (S p)) (y p)

/-- One round that fills two fields from the same messages. -/
def round2 (d n : Nat) (w : Net) (G H : Guard) (x y z : Fin n → Vote) : Prop :=
  ∃ S, w.ok d n S ∧ ∀ p, G.gives d n (heard x (S p)) (y p) ∧ H.gives d n (heard x (S p)) (z p)

/-- A chain of rounds from one field to another. -/
inductive Path
  | last (w : Net) (G : Guard)
  | more (w : Net) (G : Guard) (rest : Path)

def Path.run (d n : Nat) : Path → (Fin n → Vote) → (Fin n → Vote) → Prop
  | last w G, x, y => round d n w G x y
  | more w G rest, x, y => ∃ z, round d n w G x z ∧ rest.run d n z y

/-- A phase is one attempt to agree. It starts from the inputs and can write two things: new inputs and decisions. The paper's rule R1 makes it a tree with at most these two ends:
a stem, then a fork. The fork is one round that fills two fields (`fork`), or separate rounds that send the same field (`apart`), and then an end may be missing.
In `fork`, `none` means that the field just filled is the end itself. -/
inductive Phase
  | stem (w : Net) (G : Guard) (rest : Phase)
  | fork (w : Net) (G H : Guard) (toInput toDecision : Option Path)
  | apart (toInput toDecision : Option Path)

/-- `i` and `c` are what each machine writes as its new input and its decision. Nothing written means the old one stays. -/
def Phase.run (d n : Nat) : Phase → (x i c : Fin n → Vote) → Prop
  | stem w G rest, x, i, c => ∃ y, round d n w G x y ∧ rest.run d n y i c
  | fork w G H a b, x, i, c => ∃ y z, round2 d n w G H x y z ∧
      (match a with | none => i = y | some P => P.run d n y i) ∧ (match b with | none => c = z | some P => P.run d n z c)
  | apart a b, x, i, c =>
      (match a with | none => i = fun _ => none | some P => P.run d n x i) ∧ (match b with | none => c = fun _ => none | some P => P.run d n x c)

/-- A run of an algorithm, which is an endless list of phases. `input t p` is machine p's input at phase t, `decide t p` what it decides in that phase, if anything. -/
structure Run (d n : Nat) (A : Nat → Phase) where
  input : Nat → Fin n → Bool
  decide : Nat → Fin n → Vote
  step : ∀ t, ∃ i, (A t).run d n (fun p => some (input t p)) i (decide t) ∧ ∀ p, input (t + 1) p = (i p).getD (input t p)

/-- Two decisions, by any machines at any times, differ. -/
def Disagrees (d n : Nat) (A : Nat → Phase) : Prop := ∃ r : Run d n A, ∃ t p s q, r.decide t p = some false ∧ r.decide s q = some true
/-- Some machine never decides. -/
def Hangs (d n : Nat) (A : Nat → Phase) : Prop := ∃ r : Run d n A, ∃ p, ∀ t, r.decide t p = none
/-- The algorithm solves consensus with `n` machines: no two decisions ever differ, not even two by the same machine, and every machine decides at some time.
That a decision is always somebody's input is not asked for here, because every algorithm in the language has it (`decision_was_input` in Extra.lean). -/
def Solves (d n : Nat) (A : Nat → Phase) : Prop := ¬ Disagrees d n A ∧ ¬ Hangs d n A

/-! The paper's rules for an algorithm. -/

/-- The share is below 1. A share of 0 goes with `any` (R4). `min` and `most` are used only on the inputs themselves (R3). If the network promises a share, the guard's share is 0 or that one. -/
def Guard.fits (d : Nat) (onInputs : Bool) (w : Net) (G : Guard) : Prop :=
  G.need < d ∧ (G.need = 0 → G.pred = .any) ∧ (G.pred = .min ∨ G.pred = .most → onInputs = true) ∧ ∀ c, w.hear = some c → c < d ∧ (G.need = 0 ∨ G.need = c)

def Path.fits (d : Nat) : Bool → Path → Prop
  | b, last w G => G.fits d b w
  | b, more w G rest => G.fits d b w ∧ rest.fits d false

def Phase.fits (d : Nat) : Bool → Phase → Prop
  | b, stem w G rest => G.fits d b w ∧ rest.fits d false
  | b, fork w G H i c => G.fits d b w ∧ H.fits d b w ∧ (∀ P, i = some P → P.fits d false) ∧ (∀ P, c = some P → P.fits d false)
  | b, apart i c => (∀ P, i = some P → P.fits d b) ∧ (∀ P, c = some P → P.fits d b)

/-- `G` is no stricter than `H`. -/
def Guard.le (G H : Guard) : Prop := G.need ≤ H.need ∧ (G.pred = .any ∨ G.pred = H.pred ∨ H.pred = .all)

def Path.guards : Path → List Guard
  | last _ G => [G]
  | more _ G rest => G :: rest.guards
def Phase.guards : Phase → List Guard
  | stem _ G rest => G :: rest.guards
  | fork _ G H i c => G :: H :: ((i.map Path.guards).getD [] ++ (c.map Path.guards).getD [])
  | apart i c => (i.map Path.guards).getD [] ++ (c.map Path.guards).getD []

/-- An algorithm in the language, with every share written over `d`. All its guards can be put in order of strictness (R2). -/
def Legal (d : Nat) (A : Nat → Phase) : Prop :=
  (∀ t, (A t).fits d true) ∧ ∀ s t G H, G ∈ (A s).guards → H ∈ (A t).guards → G.le H ∨ H.le G

end Machines
