import Model
/-!
The language of Marić, Sprenger and Basin with leaders and timestamps, yes/no inputs (CAV 2017; the formal rules are in Marić's thesis, chapter 6). Only its third extension, randomness, is left out.
Built on the basic language of Model.lean. Lean 4.24.0, no Mathlib.
-/
namespace Machines

/-- Who sends to whom in a round. `all`: everybody to everybody. `cast`: only the leader sends. `conv`: everybody sends to the leader, and nobody else can write anything. -/
inductive Way | all | cast | conv
  deriving DecidableEq

/-- The traffic of one round: who sends, and what the network promises. In a `conv` round the promised share is only about what the leader hears.
`lead`: everybody hears the leader. -/
structure Link where
  way : Way
  net : Net
  lead : Bool
  deriving DecidableEq

/-- `S p q` says that machine `p` hears machine `q`. The leader is `l`. -/
def Link.ok (d n : Nat) (l : Fin n) (k : Link) (S : Fin n → Fin n → Bool) : Prop :=
  (∀ c, k.net.hear = some c → ∀ p, (k.way = .conv → p = l) → c * n < d * count (S p)) ∧
    (k.net.same = true → ∀ p q, S p = S q) ∧ (k.lead = true → ∀ p, S p l = true)

/-- What is sent, as the receivers see it: how many zeros and ones count for a machine that hears these machines. An ordinary field `x` is sent as `heard x`. -/
abbrev Sent (n : Nat) := (Fin n → Bool) → Bool → Nat

/-- `v` is the value that was set last in the group `S`. If both values were, it is the smaller one, `false`. -/
def Latest {n : Nat} (a : Fin n → Bool) (time : Fin n → Nat) (S : Fin n → Bool) (v : Bool) : Prop :=
  ∃ q, S q = true ∧ a q = v ∧ ∀ r, S r = true → time r < time q ∨ (time r = time q ∧ (v = false ∨ a r = true))
instance {n : Nat} (a : Fin n → Bool) (time : Fin n → Nat) (S : Fin n → Bool) (v : Bool) : Decidable (Latest a time S v) := by unfold Latest; infer_instance

/-- Inputs with timestamps. All machines heard count for the value among them that was set last. So `any` with share `k/d` does here what the paper's `maxts` with that share does:
if values from more than `k/d` of all machines were heard, take the latest. -/
def latest {n : Nat} (a : Fin n → Bool) (time : Fin n → Nat) : Sent n := fun S v => if Latest a time S v then count S else 0

/-- The messages that count. In a `cast` round only the leader's does. -/
def Link.counts {n : Nat} (k : Link) (l : Fin n) (S : Fin n → Bool) : Fin n → Bool := fun q => S q && (k.way != .cast || q == l)

/-- One round that fills two fields from the same messages. In a `conv` round nobody but the leader writes anything. -/
def Link.round2 (d n : Nat) (l : Fin n) (k : Link) (G H : Guard) (x : Sent n) (y z : Fin n → Vote) : Prop :=
  ∃ S, k.ok d n l S ∧ ∀ p, if k.way = .conv ∧ p ≠ l then y p = none ∧ z p = none
    else G.gives d n (x (k.counts l (S p))) (y p) ∧ H.gives d n (x (k.counts l (S p))) (z p)
/-- One round that fills one field. -/
def Link.round (d n : Nat) (l : Fin n) (k : Link) (G : Guard) (x : Sent n) (y : Fin n → Vote) : Prop :=
  ∃ S, k.ok d n l S ∧ ∀ p, if k.way = .conv ∧ p ≠ l then y p = none else G.gives d n (x (k.counts l (S p))) (y p)

/-- A chain of rounds from one field to another. -/
inductive Line
  | last (k : Link) (G : Guard)
  | more (k : Link) (G : Guard) (rest : Line)

def Line.run (d n : Nat) (l : Fin n) : Line → Sent n → (Fin n → Vote) → Prop
  | last k G, x, y => k.round d n l G x y
  | more k G rest, x, y => ∃ z, k.round d n l G x z ∧ rest.run d n l (heard z) y

/-- A phase, with the same shape as in Model.lean: a stem, then a fork into new inputs and decisions. -/
inductive Stage
  | stem (k : Link) (G : Guard) (rest : Stage)
  | fork (k : Link) (G H : Guard) (toInput toDecision : Option Line)
  | apart (toInput toDecision : Option Line)

/-- `i` and `c` are what each machine writes as its new input and its decision. The leader `l` is the same in all rounds of the phase. -/
def Stage.run (d n : Nat) (l : Fin n) : Stage → Sent n → (i c : Fin n → Vote) → Prop
  | stem k G rest, x, i, c => ∃ y, k.round d n l G x y ∧ rest.run d n l (heard y) i c
  | fork k G H a b, x, i, c => ∃ y z, k.round2 d n l G H x y z ∧
      (match a with | none => i = y | some P => P.run d n l (heard y) i) ∧ (match b with | none => c = z | some P => P.run d n l (heard z) c)
  | apart a b, x, i, c =>
      (match a with | none => i = fun _ => none | some P => P.run d n l x i) ∧ (match b with | none => c = fun _ => none | some P => P.run d n l x c)

/-- What the machines send when they send their inputs. -/
def inputs {n : Nat} (stamped : Bool) (a : Fin n → Bool) (time : Fin n → Nat) : Sent n := if stamped then latest a time else heard fun p => some (a p)

/-- A run of an algorithm, which is an endless list of phases. Every phase may have any leader. `time t p` is when machine `p` last got a new input. -/
structure LedRun (d n : Nat) (stamped : Bool) (A : Nat → Stage) where
  input : Nat → Fin n → Bool
  time : Nat → Fin n → Nat
  leader : Nat → Fin n
  decide : Nat → Fin n → Vote
  start : ∀ p, time 0 p = 0
  step : ∀ t, ∃ i, (A t).run d n (leader t) (inputs stamped (input t) (time t)) i (decide t) ∧
    ∀ p, input (t + 1) p = (i p).getD (input t p) ∧ time (t + 1) p = if i p = none then time t p else t + 1

def LedDisagrees (d n : Nat) (stamped : Bool) (A : Nat → Stage) : Prop := ∃ r : LedRun d n stamped A, ∃ t p s q, r.decide t p = some false ∧ r.decide s q = some true
def LedHangs (d n : Nat) (stamped : Bool) (A : Nat → Stage) : Prop := ∃ r : LedRun d n stamped A, ∃ p, ∀ t, r.decide t p = none
/-- With `n` machines, whoever leads, no two decisions ever differ and everybody decides at some time. -/
def LedSolves (d n : Nat) (stamped : Bool) (A : Nat → Stage) : Prop := ¬ LedDisagrees d n stamped A ∧ ¬ LedHangs d n stamped A

/-! The rules. -/

/-- The rules of Model.lean for the guard. A `cast` round has share 0 (R5) and no promised share, and only there the network may promise that all hear the leader (L2, L3).
Inputs with timestamps are read by `maxts` only (R8), which is written `any` here. -/
def Link.fits (d : Nat) (stamped onInputs : Bool) (k : Link) (G : Guard) : Prop :=
  G.fits d onInputs k.net ∧ (k.way = .cast → G.need = 0 ∧ k.net.hear = none) ∧ (k.lead = true → k.way = .cast) ∧ (stamped = true → onInputs = true → G.pred = .any)

/-- The last round of a line fills the inputs or the decisions, so it is no `conv` round (R6). -/
def Line.fits (d : Nat) (stamped : Bool) : Bool → Line → Prop
  | b, last k G => k.fits d stamped b G ∧ k.way ≠ .conv
  | b, more k G rest => k.fits d stamped b G ∧ rest.fits d stamped false
/-- Who sends in the first round. -/
def Line.first : Line → Way
  | last k _ => k.way
  | more k _ _ => k.way

/-- If the fork itself fills the inputs or the decisions, it is no `conv` round (R6), and the other field is not sent by a `cast` round next (R7). -/
def Stage.fits (d : Nat) (stamped : Bool) : Bool → Stage → Prop
  | b, stem k G rest => k.fits d stamped b G ∧ rest.fits d stamped false
  | b, fork k G H i c => k.fits d stamped b G ∧ k.fits d stamped b H ∧ (∀ P, i = some P → P.fits d stamped false) ∧ (∀ P, c = some P → P.fits d stamped false) ∧
      (i = none ∨ c = none → k.way ≠ .conv ∧ ∀ P, i = some P ∨ c = some P → P.first ≠ .cast)
  | b, apart i c => (∀ P, i = some P → P.fits d stamped b) ∧ (∀ P, c = some P → P.fits d stamped b)

def Line.guards : Line → List Guard
  | last _ G => [G]
  | more _ G rest => G :: rest.guards
def Stage.guards : Stage → List Guard
  | stem _ G rest => G :: rest.guards
  | fork _ G H i c => G :: H :: ((i.map Line.guards).getD [] ++ (c.map Line.guards).getD [])
  | apart i c => (i.map Line.guards).getD [] ++ (c.map Line.guards).getD []

/-- An algorithm in the language, with every share written over `d`. All its guards can be put in order of strictness (R2). -/
def LedLegal (d : Nat) (stamped : Bool) (A : Nat → Stage) : Prop :=
  (∀ t, (A t).fits d stamped true) ∧ ∀ s t G H, G ∈ (A s).guards → H ∈ (A t).guards → G.le H ∨ H.le G

/-! With fewer than `d` machines, one vote is more than the share 1/d. So what a `conv` round leaves with the leader can then pass a guard that it never passes in larger systems.
This cannot happen if the share is 0 wherever such a field is sent. -/

/-- The share is 0 in every round right after a `conv` round. `after` says whether the round before this line was one. -/
def Line.light : Bool → Line → Prop
  | after, last _ G => after = true → G.need = 0
  | after, more k G rest => (after = true → G.need = 0) ∧ rest.light (k.way == .conv)
def Stage.light : Bool → Stage → Prop
  | after, stem k G rest => (after = true → G.need = 0) ∧ rest.light (k.way == .conv)
  | after, fork k G H i c => (after = true → G.need = 0 ∧ H.need = 0) ∧ (∀ P, i = some P → P.light (k.way == .conv)) ∧ (∀ P, c = some P → P.light (k.way == .conv))
  | after, apart i c => (∀ P, i = some P → P.light after) ∧ (∀ P, c = some P → P.light after)

end Machines
