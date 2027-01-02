import Defs
/-!
# The certificate checker

A *partial arrangement* `p : List (Option Nat)` shows some entries and leaves the others blank (`none`).
`chk G todo p s` reads a stream `s` of numbers.  A `0` means: branch on the place of the next token in `todo`
(it must be at a blank).  A number `w > 0` ends the branch and must pass the test `G w p`.
The stream itself is not trusted.
-/
namespace Cyc

variable {α : Type}

/-! ## Moves as programs -/

def rot (r : Bool) : List α → List α
  | a :: b :: c :: d :: v => if r then d :: a :: b :: c :: v else b :: c :: d :: a :: v
  | l => l

def rotAt (r : Bool) : Nat → List α → List α
  | 0, l => rot r l
  | i + 1, x :: l => x :: rotAt r i l
  | _ + 1, [] => []

/-- Run at most `k` moves of the word `w`: base 32 digits `2*i+r`, least digit first, closed by a last digit 1. -/
def run : Nat → Nat → List α → List α
  | 0, _, l => l
  | k + 1, w, l => if Nat.ble w 1 then l else run k (w / 32) (rotAt (w % 2 == 1) (w % 32 / 2) l)

theorem rot_within (r : Bool) (l : List Nat) : Within 1 l (rot r l) := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] => exact Within.refl _ _
  | a :: b :: c :: d :: v =>
    cases r
    · exact Within.one (Move.left [] v a b c d)
    · exact Within.one (Move.right [] v a b c d)

theorem rotAt_within (r : Bool) (i : Nat) (l : List Nat) : Within 1 l (rotAt r i l) := by
  induction i generalizing l with
  | zero => exact rot_within r l
  | succ i ih =>
    cases l with
    | nil => exact Within.refl _ _
    | cons x l => simpa using (ih l).append [x] []

theorem run_within (k w : Nat) (l : List Nat) : Within k l (run k w l) := by
  induction k generalizing w l with
  | zero => exact Within.refl _ _
  | succ k ih =>
    unfold run
    split
    · exact Within.refl _ _
    · exact ((rotAt_within _ _ l).trans (ih _ _)).mono (by omega)

/-! ## Partial arrangements -/

/-- `p` agrees with `l` wherever `p` is not blank. -/
inductive Fits : List (Option Nat) → List Nat → Prop
  | nil : Fits [] []
  | blank {p l} (x : Nat) : Fits p l → Fits (none :: p) (x :: l)
  | known {p l} (x : Nat) : Fits p l → Fits (some x :: p) (x :: l)

theorem Fits.cons_iff {o : Option Nat} {x : Nat} {p : List (Option Nat)} {l : List Nat} :
    Fits (o :: p) (x :: l) ↔ (o = none ∨ o = some x) ∧ Fits p l := by
  constructor
  · intro h
    cases h with
    | blank _ h => exact ⟨.inl rfl, h⟩
    | known _ h => exact ⟨.inr rfl, h⟩
  · rintro ⟨rfl | rfl, h⟩
    · exact .blank x h
    · exact .known x h

theorem rot_fits (r : Bool) {p : List (Option Nat)} {l : List Nat} (h : Fits p l) : Fits (rot r p) (rot r l) := by
  match p, l, h with
  | [], [], h => exact h
  | [_], [_], h => exact h
  | [_, _], [_, _], h => exact h
  | [_, _, _], [_, _, _], h => exact h
  | o1 :: o2 :: o3 :: o4 :: p, x1 :: x2 :: x3 :: x4 :: l, h =>
    simp only [Fits.cons_iff] at h
    obtain ⟨h1, h2, h3, h4, h⟩ := h
    cases r <;> simp only [rot, Fits.cons_iff, if_true, Bool.false_eq_true, if_false]
    · exact ⟨h2, h3, h4, h1, h⟩
    · exact ⟨h4, h1, h2, h3, h⟩

theorem rotAt_fits (r : Bool) (i : Nat) {p : List (Option Nat)} {l : List Nat} (h : Fits p l) :
    Fits (rotAt r i p) (rotAt r i l) := by
  induction i generalizing p l with
  | zero => exact rot_fits r h
  | succ i ih =>
    cases h with
    | nil => exact .nil
    | blank x h => exact .blank x (ih h)
    | known x h => exact .known x (ih h)

theorem run_fits (k w : Nat) {p : List (Option Nat)} {l : List Nat} (h : Fits p l) :
    Fits (run k w p) (run k w l) := by
  induction k generalizing w p l with
  | zero => exact h
  | succ k ih =>
    unfold run
    split
    · exact h
    · exact ih _ (rotAt_fits _ _ h)

/-! ## The checker -/

abbrev PL := List (Option Nat)

/-- Put token `t` at every blank in turn. -/
def scan (f : PL → List Nat → Option (List Nat)) (t : Nat) : PL → PL → List Nat → Option (List Nat)
  | _, [], s => some s
  | pre, none :: q, s =>
    match f (pre ++ some t :: q) s with
    | some s' => scan f t (pre ++ [none]) q s'
    | none => none
  | pre, some v :: q, s => if v == t then none else scan f t (pre ++ [some v]) q s

def chk (G : Nat → PL → Bool) : List Nat → PL → List Nat → Option (List Nat)
  | _, _, [] => none
  | [], p, w :: s => if G w p then some s else none
  | t :: ts, p, w :: s => if w == 0 then scan (chk G ts) t [] p s else if G w p then some s else none

theorem scan_sound (f : PL → List Nat → Option (List Nat)) (t : Nat) (Good : List Nat → Prop)
    (hf : ∀ p s s', f p s = some s' → ∀ l, Fits p l → Good l) :
    ∀ (q pre : PL) (s s' : List Nat), scan f t pre q s = some s' →
      ∀ (a b : List Nat), Fits q b → (∀ q' b', Fits q' b' → Fits (pre ++ q') (a ++ b')) → t ∈ b → Good (a ++ b) := by
  intro q
  induction q with
  | nil => intro pre s s' _ a b hb _ ht; cases hb; cases ht
  | cons o q ih =>
    intro pre s s' h a b hb hpre ht
    cases hb with
    | @blank _ l x hl =>
      simp only [scan] at h
      split at h
      · rename_i s1 h1
        by_cases hx : t = x
        · subst hx
          exact hf _ _ _ h1 _ (hpre _ _ (.known t hl))
        · have ht' : t ∈ l := by simpa [hx] using ht
          have := ih (pre ++ [none]) s1 s' h (a ++ [x]) l hl
            (fun q' b' h' => by simpa using hpre _ _ (.blank x h')) ht'
          simpa using this
      · cases h
    | @known _ l x hl =>
      simp only [scan] at h
      split at h
      · cases h
      · rename_i hx
        have hx : ¬ x = t := by simpa using hx
        have ht' : t ∈ l := by simpa [Ne.symm hx] using ht
        have := ih (pre ++ [some x]) s s' h (a ++ [x]) l hl
          (fun q' b' h' => by simpa using hpre _ _ (.known x h')) ht'
        simpa using this

/-- If the checker accepts, every list that fits `p` and holds the tokens fits some `q` that passes the test. -/
theorem chk_sound (G : Nat → PL → Bool) : ∀ (ts : List Nat) (p : PL) (s s' : List Nat), chk G ts p s = some s' →
    ∀ l, Fits p l → (∀ t ∈ ts, t ∈ l) → ∃ w q, G w q = true ∧ Fits q l := by
  intro ts
  induction ts with
  | nil =>
    intro p s s' h l hl _
    cases s with
    | nil => cases h
    | cons w s =>
      simp only [chk] at h
      split at h
      · rename_i hg; exact ⟨w, p, hg, hl⟩
      · cases h
  | cons t ts ih =>
    intro p s s' h l hl ht
    cases s with
    | nil => cases h
    | cons w s =>
      simp only [chk] at h
      split at h
      · have := scan_sound (chk G ts) t (fun l => (∀ t ∈ ts, t ∈ l) → ∃ w q, G w q = true ∧ Fits q l)
          (fun p s s' h l hl hts => ih p s s' h l hl hts) p [] s s' h [] l hl (fun _ _ h => h) (ht t (by simp))
        exact this (fun t h => ht t (by simp [h]))
      · split at h
        · rename_i hg; exact ⟨w, p, hg, hl⟩
        · cases h

/-! ## Reading off the result -/

theorem Fits.blanks (l : List Nat) : Fits (List.replicate l.length none) l := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .blank x ih

theorem Fits.length {p : PL} {l : List Nat} (h : Fits p l) : p.length = l.length := by
  induction h with
  | nil => rfl
  | blank _ _ ih => simp [ih]
  | known _ _ ih => simp [ih]

theorem Fits.take {p : PL} {l : List Nat} (h : Fits p l) (i : Nat) : Fits (p.take i) (l.take i) := by
  induction h generalizing i with
  | nil => simpa using Fits.nil
  | blank x _ ih => cases i with
    | zero => exact .nil
    | succ i => exact .blank x (ih i)
  | known x _ ih => cases i with
    | zero => exact .nil
    | succ i => exact .known x (ih i)

theorem Fits.drop {p : PL} {l : List Nat} (h : Fits p l) (i : Nat) : Fits (p.drop i) (l.drop i) := by
  induction h generalizing i with
  | nil => simpa using Fits.nil
  | blank x h ih => cases i with
    | zero => exact .blank x h
    | succ i => simpa using ih i
  | known x h ih => cases i with
    | zero => exact .known x h
    | succ i => simpa using ih i

theorem Fits.all_known : ∀ {m l : List Nat}, Fits (m.map some) l → l = m
  | [], _, h => by cases h; rfl
  | x :: m, _, h => by
    cases h with
    | known _ h => rw [Fits.all_known h]

end Cyc
