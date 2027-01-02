import Count
/-!
Which algorithms are correct, read off the text. This is Theorem 12 of the paper, with two repairs (see `Good`).
A threshold or promise k/d gets the level k+1, and "no such line" or "no such promise" gets level 0. Lean 4.24.0, no Mathlib.
-/
namespace Wide

def lev : Option Nat → Nat | none => 0 | some k => k + 1

/-- Level of the `uni` line. -/
def Rule.one (R : Rule) : Nat := lev R.uni
/-- Lowest level of a `mult` line, or 0 if there is none. -/
def lowest : List (Nat × Op) → Nat
  | [] => 0
  | l :: L => if lowest L = 0 then l.1 + 1 else min (l.1 + 1) (lowest L)
def Rule.two (R : Rule) : Nat := lowest R.mult
/-- The `mult` line that counts at level `l`. -/
def Rule.line (R : Rule) (l : Nat) : Option Op := (R.mult.find? fun x => x.1 < l).map (·.2)
def Net.lv (w : Net) : Nat := lev w.hear

/-- Level at which "only one value" / "several values" can count in the first round, given the permanent promise. -/
def Alg.one0 (A : Alg) : Nat := max (A.rule 0).one (A.always 0).lv
def Alg.two0 (A : Alg) : Nat := max (A.rule 0).two (A.always 0).lv

/-- Definition 11, part 4, for the share of level `k`: once more than that share has the same input, the first round can't give another value.
In shares: uni ≥ 1 - share and mult/2 ≥ 1 - share. -/
def Alg.fits (d : Nat) (A : Alg) (k : Nat) : Prop := d + 2 ≤ A.one0 + k ∧ 2 * d + 3 ≤ A.two0 + 2 * k

/-- Non-preserving round (Definition 6) with a promise of level `h`: whoever hears no blanks writes a value. -/
def Rule.firm (R : Rule) (h : Nat) : Prop := 1 ≤ R.one ∧ 1 ≤ R.two ∧ R.one ≤ h ∧ R.two ≤ h
/-- Solo-safe round (Definition 6): if everybody has the same value, everybody keeps it. -/
def Rule.solo (R : Rule) (h : Nat) : Prop := 1 ≤ R.one ∧ R.one ≤ h

/-- The first condition of a unifier (Definition 10) for a promise of level `h` in the first round. -/
def Alg.opens (d : Nat) (A : Alg) (h : Nat) : Prop := (A.rule 0).two ≤ h ∧ ((A.rule 0).one ≤ h ∨ A.fits d h)
/-- Definition 10. -/
def Alg.unifier (d : Nat) (A : Alg) (w : Nat → Net) : Prop :=
  A.opens d (w 0).lv ∧ ∃ e, e < A.ir ∧ (w e).same = true ∧ (∀ i, 1 ≤ i → i ≤ e → (A.rule i).firm (w i).lv) ∧ ∀ i, e < i → i < A.ir → (A.rule i).solo (w i).lv
def Alg.decider (A : Alg) (w : Nat → Net) : Prop := ∀ i, i < A.r → (A.rule i).solo (w i).lv

/-- In every phase, either nobody has a blank when the new input is written, or a value is already safe. The paper overlooks this case (see `Printed.lean`). -/
def Alg.steady (d : Nat) (A : Alg) : Prop := A.opens d (A.always 0).lv ∧ ∀ i, 1 ≤ i → i < A.ir → (A.rule i).firm (A.always i).lv

/-- Definition 11: syntactically safe. First repair: a `mult` line must use `smor` only if it can ever count. Second repair: in a steady algorithm the promise in the deciding round helps like a threshold. -/
structure Alg.safe (d : Nat) (A : Alg) : Prop where
  two : 1 ≤ (A.rule 0).two
  one : ∀ i, i < A.r → 1 ≤ (A.rule i).one
  smor : ∀ l, l ≤ d → (A.always 0).lv ≤ l → (A.rule 0).line l ≠ some .min
  share : A.fits d (A.rule A.ir).one ∨ (A.steady d ∧ A.fits d (A.always A.ir).lv)

/-- The characterisation: safe, and a unifier comes before or together with a decider. -/
def Alg.good (d : Nat) (A : Alg) : Prop := A.safe d ∧ ∃ i j, i ≤ j ∧ j < A.k ∧ A.unifier d (A.special i) ∧ A.decider (A.special j)

/-! ### Small facts about levels -/
variable {d n : Nat}
theorem lowest_zero : ∀ {L : List (Nat × Op)}, lowest L = 0 ↔ L = []
  | [] => by simp [lowest]
  | l :: L => by simp only [lowest]; split <;> simp; omega
theorem find_none : ∀ {L : List (Nat × Op)} {l : Nat}, (L.find? fun x => x.1 < l) = none ↔ lowest L = 0 ∨ l < lowest L
  | [], l => by simp [lowest]
  | x :: L, l => by
    have ih := find_none (L := L) (l := l)
    simp only [List.find?_cons, lowest]
    by_cases h : x.1 < l
    · simp only [h, decide_true]; split <;> simp <;> omega
    · simp only [h, decide_false, ih]; split <;> omega
theorem line_none {R : Rule} {l : Nat} : R.line l = none ↔ R.two = 0 ∨ l < R.two := by
  simp only [Rule.line, Option.map_eq_none_iff, Rule.two]; exact find_none
theorem line_some {R : Rule} {l : Nat} (h : 1 ≤ R.two) (hl : R.two ≤ l) : ∃ o, R.line l = some o := by
  cases e : R.line l with
  | some o => exact ⟨o, rfl⟩
  | none => have := line_none.1 e; omega
theorem line_le {R : Rule} {l : Nat} {o : Op} (h : R.line l = some o) : 1 ≤ R.two ∧ R.two ≤ l := by
  have : ¬ (R.two = 0 ∨ l < R.two) := fun c => by rw [line_none.2 c] at h; cases h
  omega
theorem pick_line (hn : 0 < n) (R : Rule) (s : Nat) : R.pick d n s = R.line (slot d n s) := by
  simp only [Rule.pick, Rule.line, lt_slot hn]
theorem lev_ok (hn : 0 < n) {u : Option Nat} {c : Nat} : (∀ k, u = some k → k * n < d * c) ↔ lev u ≤ slot d n c := by
  cases u with
  | none => simp [lev]
  | some k => simp only [lev, Nat.succ_le, lt_slot hn, Option.some.injEq]; exact ⟨fun h => h k rfl, fun h j e => e ▸ h⟩
theorem one_ok (hn : 0 < n) {R : Rule} {c : Nat} : (∃ k, R.uni = some k ∧ k * n < d * c) ↔ 1 ≤ R.one ∧ R.one ≤ slot d n c := by
  rw [Rule.one]; cases R.uni with
  | none => simp [lev]
  | some k => simp [lev, Nat.succ_le, lt_slot hn]
theorem net_ok (hn : 0 < n) {w : Net} {S : Fin n → Fin n → Bool} : w.ok d S ↔ (∀ p, w.lv ≤ slot d n (count (S p))) ∧ (w.same = true → ∀ p q, S p = S q) := by
  simp only [Net.ok, Net.lv, ← lev_ok hn]
  exact and_congr_left fun _ => ⟨fun h p k e => h k e p, fun h k e p => h p k e⟩

end Wide
