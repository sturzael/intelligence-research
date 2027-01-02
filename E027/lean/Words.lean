import Base
/-! The vocabulary of the proof. The large system has `n` machines, the small one has `d + 1`. Large fields are called `x`, small ones `x'`. -/
namespace Machines
variable {n d : Nat}

/-- Inputs, seen as a field. -/
def full (a : Fin n → Bool) : Fin n → Vote := fun p => some (a p)
/-- The next inputs: what was written, or else the old input. -/
def next (a : Fin n → Bool) (i : Fin n → Vote) : Fin n → Bool := fun p => (i p).getD (a p)

/-- Nobody is blank. -/
def Filled (x : Fin n → Vote) : Prop := ∀ q, x q ≠ none
/-- Both values occur. -/
def Mixed (x : Fin n → Vote) : Prop := ∀ v, ∃ q, x q = some v
/-- At most one value occurs. -/
def Single (x : Fin n → Vote) : Prop := ∃ v, ∀ q, x q ≠ some v

/-- The small field has its share of every kind of vote in the large one. -/
def Fits (x : Fin n → Vote) (x' : Fin (d + 1) → Vote) : Prop := ∀ u, slot d n (num x u) ≤ num x' u
/-- At most two of the three kinds 0, 1 and blank occur in `x`, and `x'` has its share of each. -/
def Exact (x : Fin n → Vote) (x' : Fin (d + 1) → Vote) : Prop := (Filled x ∨ Single x) ∧ Fits x x'
/-- `x'` has both values, no blanks, and its share of each value in `x`. This works even if `x` has all three kinds. -/
def Rich (x : Fin n → Vote) (x' : Fin (d + 1) → Vote) : Prop := Filled x' ∧ Mixed x' ∧ ∀ v, slot d n (num x (some v)) ≤ num x' (some v)
def Start (x : Fin n → Vote) (x' : Fin (d + 1) → Vote) : Prop := Rich x x' ∨ Exact x x'
/-- The small system can get, by `R`, every field without blanks, or `y` has at most one value and it can get every field made of votes that occur in `y`. -/
def Reach (R : (Fin (d + 1) → Vote) → Prop) (y : Fin n → Vote) : Prop :=
  (∀ y', Filled y' → R y') ∨ (Single y ∧ ∀ y' : Fin (d + 1) → Vote, (∀ j, ∃ q, y q = y' j) → R y')

/-- What both guards let a machine write that hears the machines in `S`. -/
def Pair (d n : Nat) (G H : Guard) (x : Fin n → Vote) (S : Fin n → Bool) (a b : Vote) : Prop :=
  G.gives d n (heard x S) a ∧ H.gives d n (heard x S) b
/-- In a round that fills two fields, every small machine may take any pair of votes that some large machine could have taken. -/
def Copies (w : Net) (G H : Guard) (x : Fin n → Vote) (S : Fin n → Fin n → Bool) (x' : Fin (d + 1) → Vote) : Prop :=
  ∀ (m : Fin (d + 1) → Fin n) (y' z' : Fin (d + 1) → Vote), (∀ j, Pair d n G H x (S (m j)) (y' j) (z' j)) → round2 d (d + 1) w G H x' y' z'
/-- The one situation where a small system may be unable to copy a round exactly: all hear the same few machines, with both values among them, one guard needs nothing and the other just a bit more. -/
def Corner (d n : Nat) (w : Net) (G H : Guard) (x : Fin n → Vote) (S : Fin n → Bool) : Prop :=
  w.same = true ∧ w.hear = none ∧ (∀ v, 0 < heard x S v) ∧ slot d n (heard x S false + heard x S true) = 1 ∧
    ((G.need = 0 ∧ H.need = 1) ∨ (G.need = 1 ∧ H.need = 0))

/-- What follows the fork on one side: nothing, or a path. Same as in `Phase.run`. -/
def tail (d n : Nat) (a : Option Path) (y i : Fin n → Vote) : Prop := match a with | none => i = y | some P => P.run d n y i
/-- `y'` is good enough for the input side: whatever the large system makes of `y`, the small one can keep up from `y'`. -/
def Good (a : Option Path) (x : Fin n → Bool) (x' : Fin (d + 1) → Bool) (y : Fin n → Vote) (y' : Fin (d + 1) → Vote) : Prop :=
  match a with | none => Fits (full (next x y)) (full (next x' y')) | some _ => Start y y'
/-- Does the vote `u` help to get `w` through the first round of what follows? -/
def supports (b : Option Path) (w : Bool) (u : Vote) : Bool := match b with
  | none => u == some w
  | some (.last _ K) => if K.pred = .all then u == some w else u != none
  | some (.more _ K _) => if K.pred = .all then u == some w else u != none
/-- `z'` lets machine 0 stay undecided where some large machine did, or else lets two machines decide differently. -/
def Quiet (z : Fin n → Vote) (z' : Fin (d + 1) → Vote) : Prop :=
  Mixed z' ∨ (∀ j, z' j = none) ∨ (Single z ∧ slot d n (num z none) ≤ num z' none ∧ ((∃ q, z q = none) → z' 0 = none))

/-- What the small system can do in the joint round when some large machine stays undecided. Either it keeps up, or it has a trap for itself:
it can make all inputs `v` while `!v` is decided, and it can also get `v`'s and blanks there while machine 0 may stay undecided. -/
def Handles (w : Net) (G H : Guard) (a : Option Path) (x : Fin n → Bool) (x' : Fin (d + 1) → Bool) (y z : Fin n → Vote) (s' : Fin (d + 1) → Vote) : Prop :=
  (∃ y' z', round2 d (d + 1) w G H s' y' z' ∧ Good a x x' y y' ∧ Quiet z z') ∨
  ∃ v y' z', round2 d (d + 1) w G H s' (fun _ => some v) (fun _ => some (!v)) ∧ round2 d (d + 1) w G H s' y' z' ∧ Quiet z z' ∧
    (∀ j, y' j = some v ∨ y' j = none) ∧ (a = none → ∀ j, y' j = some v) ∧ slot d n (num y (some false) + num y (some true)) ≤ num y' (some v)
/-- The same for a whole phase. `out i c`: the small system can write new inputs `i` and decisions `c`. Either it keeps up with the large inputs `goal` and machine 0 stays undecided,
or two machines decide differently, or all inputs can become `v`, once with `!v` decided and once with machine 0 undecided. -/
def Escapes (out : (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop) (goal : Fin n → Bool) (x' : Fin (d + 1) → Bool) : Prop :=
  (∃ i c, out i c ∧ Fits (full goal) (full (next x' i)) ∧ c 0 = none) ∨ (∃ i c, out i c ∧ Mixed c) ∨
  ∃ v, (∃ i c, out i c ∧ (∀ j, next x' i j = v) ∧ ∃ j, c j = some (!v)) ∧ ∃ i c, out i c ∧ (∀ j, next x' i j = v) ∧ c 0 = none
end Machines
