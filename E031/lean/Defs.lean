/-!
# Sorting by rotations of four consecutive entries

An arrangement of `n` cards is a list `l` with `l.Perm (List.range n)`.
A move picks four consecutive entries and rotates them by one place, to the left or to the right:
this multiplies the permutation by the 4-cycle `(i, i+1, i+2, i+3)` or its inverse.
-/
namespace Cyc

/-- One move: rotate a window of four consecutive entries by one place. -/
inductive Move : List Nat → List Nat → Prop
  | left  (u v : List Nat) (a b c d : Nat) : Move (u ++ a :: b :: c :: d :: v) (u ++ b :: c :: d :: a :: v)
  | right (u v : List Nat) (a b c d : Nat) : Move (u ++ a :: b :: c :: d :: v) (u ++ d :: a :: b :: c :: v)

/-- `Reach k l l'`: exactly `k` moves lead from `l` to `l'`. -/
inductive Reach : Nat → List Nat → List Nat → Prop
  | refl (l : List Nat) : Reach 0 l l
  | step {k : Nat} {l l' l'' : List Nat} : Move l l' → Reach k l' l'' → Reach (k + 1) l l''

/-- `Within k l l'`: at most `k` moves lead from `l` to `l'`. -/
def Within (k : Nat) (l l' : List Nat) : Prop := ∃ j, j ≤ k ∧ Reach j l l'

/-- `l` is a permutation of `0, 1, ..., n-1`. -/
def IsPerm (n : Nat) (l : List Nat) : Prop := l.Perm (List.range n)

/-- `l` can be sorted with at most `k` moves. -/
def Sortable (n k : Nat) (l : List Nat) : Prop := Within k l (List.range n)

/-! ## Basic facts -/

theorem Move.symm {l l' : List Nat} (h : Move l l') : Move l' l := by
  cases h with
  | left u v a b c d => exact Move.right u v b c d a
  | right u v a b c d => exact Move.left u v d a b c

theorem Move.perm {l l' : List Nat} (h : Move l l') : l.Perm l' := by
  cases h with
  | left u v a b c d =>
    exact List.Perm.append_left u ((List.perm_middle (l₁ := [b, c, d]) (l₂ := v)).symm)
  | right u v a b c d =>
    exact List.Perm.append_left u (List.perm_middle (l₁ := [a, b, c]) (l₂ := v))

theorem Move.append {l l' : List Nat} (h : Move l l') (x y : List Nat) : Move (x ++ l ++ y) (x ++ l' ++ y) := by
  cases h with
  | left u v a b c d => simpa using Move.left (x ++ u) (v ++ y) a b c d
  | right u v a b c d => simpa using Move.right (x ++ u) (v ++ y) a b c d

theorem Move.reverse {l l' : List Nat} (h : Move l l') : Move l.reverse l'.reverse := by
  cases h with
  | left u v a b c d => simpa using Move.right v.reverse u.reverse d c b a
  | right u v a b c d => simpa using Move.left v.reverse u.reverse d c b a

theorem Move.map (f : Nat → Nat) {l l' : List Nat} (h : Move l l') : Move (l.map f) (l'.map f) := by
  cases h with
  | left u v a b c d => simpa using Move.left (u.map f) (v.map f) (f a) (f b) (f c) (f d)
  | right u v a b c d => simpa using Move.right (u.map f) (v.map f) (f a) (f b) (f c) (f d)

theorem Reach.lift (F : List Nat → List Nat) (hF : ∀ l l', Move l l' → Move (F l) (F l'))
    {k : Nat} {l l' : List Nat} (h : Reach k l l') : Reach k (F l) (F l') := by
  induction h with
  | refl l => exact Reach.refl _
  | step m _ ih => exact Reach.step (hF _ _ m) ih

theorem Reach.perm {k : Nat} {l l' : List Nat} (h : Reach k l l') : l.Perm l' := by
  induction h with
  | refl l => exact List.Perm.refl _
  | step m _ ih => exact m.perm.trans ih

theorem Reach.trans {j k : Nat} {l l' l'' : List Nat} (h : Reach j l l') (h' : Reach k l' l'') :
    Reach (j + k) l l'' := by
  induction h with
  | refl l => simpa using h'
  | @step i _ _ _ m _ ih =>
    have := Reach.step m (ih h')
    rwa [show i + 1 + k = i + k + 1 by omega]

theorem Within.refl (k : Nat) (l : List Nat) : Within k l l := ⟨0, Nat.zero_le _, Reach.refl l⟩

theorem Within.one {l l' : List Nat} (h : Move l l') : Within 1 l l' :=
  ⟨1, Nat.le_refl _, Reach.step h (Reach.refl _)⟩

theorem Within.mono {j k : Nat} {l l' : List Nat} (h : Within j l l') (hjk : j ≤ k) : Within k l l' :=
  let ⟨i, hi, r⟩ := h; ⟨i, Nat.le_trans hi hjk, r⟩

theorem Within.trans {j k : Nat} {l l' l'' : List Nat} (h : Within j l l') (h' : Within k l' l'') :
    Within (j + k) l l'' :=
  let ⟨a, ha, r⟩ := h; let ⟨b, hb, r'⟩ := h'; ⟨a + b, Nat.add_le_add ha hb, r.trans r'⟩

theorem Within.perm {k : Nat} {l l' : List Nat} (h : Within k l l') : l.Perm l' :=
  let ⟨_, _, r⟩ := h; r.perm

theorem Within.append {k : Nat} {l l' : List Nat} (h : Within k l l') (x y : List Nat) :
    Within k (x ++ l ++ y) (x ++ l' ++ y) :=
  let ⟨i, hi, r⟩ := h; ⟨i, hi, r.lift (fun l => x ++ l ++ y) (fun _ _ m => m.append x y)⟩

theorem Within.reverse {k : Nat} {l l' : List Nat} (h : Within k l l') : Within k l.reverse l'.reverse :=
  let ⟨i, hi, r⟩ := h; ⟨i, hi, r.lift _ (fun _ _ m => m.reverse)⟩

theorem Within.map (f : Nat → Nat) {k : Nat} {l l' : List Nat} (h : Within k l l') :
    Within k (l.map f) (l'.map f) :=
  let ⟨i, hi, r⟩ := h; ⟨i, hi, r.lift _ (fun _ _ m => m.map f)⟩

end Cyc
