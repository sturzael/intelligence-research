/-!
# Sorting by rotations of `m+1` consecutive entries  (`k = m+1`)

A move picks `m+1` consecutive entries and rotates them by one place, to the left or to the right:
in group terms it multiplies by a cycle `(i, i+1, ..., i+k-1)` or its inverse, without wrap-around.
-/
namespace Win

/-- One move: rotate a window of `m+1` consecutive entries by one place. -/
inductive Move (m : Nat) : List Nat → List Nat → Prop
  | left  (u v w : List Nat) (a : Nat) (h : w.length = m) : Move m (u ++ (a :: w) ++ v) (u ++ (w ++ [a]) ++ v)
  | right (u v w : List Nat) (a : Nat) (h : w.length = m) : Move m (u ++ (w ++ [a]) ++ v) (u ++ (a :: w) ++ v)

/-- `Reach m N l l'`: exactly `N` moves lead from `l` to `l'`. -/
inductive Reach (m : Nat) : Nat → List Nat → List Nat → Prop
  | refl (l : List Nat) : Reach m 0 l l
  | step {N : Nat} {l l' l'' : List Nat} : Move m l l' → Reach m N l' l'' → Reach m (N + 1) l l''

variable {m : Nat}

theorem Move.perm {l l' : List Nat} (h : Move m l l') : l.Perm l' := by
  cases h with
  | left u v w a h =>
    exact ((List.perm_append_singleton a w).symm.append_left u).append_right v
  | right u v w a h =>
    exact ((List.perm_append_singleton a w).append_left u).append_right v

theorem Move.append {l l' : List Nat} (h : Move m l l') (x y : List Nat) : Move m (x ++ l ++ y) (x ++ l' ++ y) := by
  cases h with
  | left u v w a h => simpa using Move.left (x ++ u) (v ++ y) w a h
  | right u v w a h => simpa using Move.right (x ++ u) (v ++ y) w a h

theorem Move.reverse {l l' : List Nat} (h : Move m l l') : Move m l.reverse l'.reverse := by
  cases h with
  | left u v w a h => simpa using Move.right v.reverse u.reverse w.reverse a (by simpa using h)
  | right u v w a h => simpa using Move.left v.reverse u.reverse w.reverse a (by simpa using h)

theorem Move.symm {l l' : List Nat} (h : Move m l l') : Move m l' l := by
  cases h with
  | left u v w a h => exact Move.right u v w a h
  | right u v w a h => exact Move.left u v w a h

theorem Reach.perm {N : Nat} {l l' : List Nat} (h : Reach m N l l') : l.Perm l' := by
  induction h with
  | refl l => exact List.Perm.refl _
  | step m _ ih => exact m.perm.trans ih

theorem Reach.len {N : Nat} {l l' : List Nat} (h : Reach m N l l') : l.length = l'.length := h.perm.length_eq

theorem Reach.trans {M N : Nat} {l l' l'' : List Nat} (h : Reach m M l l') (h' : Reach m N l' l'') :
    Reach m (M + N) l l'' := by
  induction h with
  | refl l => simpa using h'
  | @step i _ _ _ s _ ih =>
    have := Reach.step s (ih h')
    rwa [show i + 1 + N = i + N + 1 by omega]

theorem Reach.one {l l' : List Nat} (h : Move m l l') : Reach m 1 l l' := .step h (.refl _)

theorem Reach.ctx {N : Nat} {l l' : List Nat} (h : Reach m N l l') (x y : List Nat) :
    Reach m N (x ++ l ++ y) (x ++ l' ++ y) := by
  induction h with
  | refl l => exact .refl _
  | step s _ ih => exact .step (s.append x y) ih

theorem Reach.reverse {N : Nat} {l l' : List Nat} (h : Reach m N l l') : Reach m N l.reverse l'.reverse := by
  induction h with
  | refl l => exact .refl _
  | step s _ ih => exact .step s.reverse ih

theorem Reach.symm {N : Nat} {l l' : List Nat} (h : Reach m N l l') : Reach m N l' l := by
  induction h with
  | refl l => exact .refl _
  | @step n _ _ _ s _ ih => simpa using ih.trans (.one s.symm)

theorem Reach.cast {M N : Nat} {l l' a b : List Nat} (h : Reach m M l l') (e : M = N) (e1 : l = a) (e2 : l' = b) :
    Reach m N a b := by subst e e1 e2; exact h

theorem Reach.to {N : Nat} {l a b : List Nat} (h : Reach m N l a) (e : a = b) : Reach m N l b := e ▸ h

theorem Reach.frm {N : Nat} {l a b : List Nat} (h : Reach m N a l) (e : b = a) : Reach m N b l := e ▸ h

/-- A card jumps to the right over `q` groups of `m` cards in `q` moves. -/
theorem jumpR (x : Nat) : ∀ (q : Nat) (w : List Nat), w.length = m * q → Reach m q (x :: w) (w ++ [x]) := by
  intro q
  induction q with
  | zero => intro w h; have : w = [] := List.length_eq_zero_iff.1 (by simpa using h); subst this; exact .refl _
  | succ q ih =>
    intro w h
    rw [Nat.mul_succ] at h
    have h1 : (w.take m).length = m := by rw [List.length_take]; omega
    have h2 : (w.drop m).length = m * q := by rw [List.length_drop]; omega
    have s1 := Reach.one (Move.left [] (w.drop m) (w.take m) x h1)
    have s2 := (ih _ h2).ctx (w.take m) []
    refine (s1.trans (s2.cast rfl ?_ rfl)).cast (by omega) ?_ ?_
    · simp
    · simp
    · simp [← List.append_assoc]

/-- A card jumps to the left over `q` groups of `m` cards in `q` moves. -/
theorem jumpL (x : Nat) (q : Nat) (w : List Nat) (h : w.length = m * q) : Reach m q (w ++ [x]) (x :: w) := by
  have := (jumpR (m := m) x q w.reverse (by simpa using h)).reverse
  simpa using this

theorem Reach.jR {N : Nat} {l : List Nat} (q : Nat) (u w v : List Nat) (x : Nat) (hw : w.length = m * q)
    (h : Reach m N l (u ++ x :: w ++ v)) : Reach m (N + q) l (u ++ w ++ x :: v) := by
  refine h.trans (((jumpR x q w hw).ctx u v).cast rfl ?_ ?_) <;> simp

theorem Reach.jL {N : Nat} {l : List Nat} (q : Nat) (u w v : List Nat) (x : Nat) (hw : w.length = m * q)
    (h : Reach m N l (u ++ w ++ x :: v)) : Reach m (N + q) l (u ++ x :: w ++ v) := by
  refine h.trans (((jumpL x q w hw).ctx u v).cast rfl ?_ ?_) <;> simp

/-- **Any** list of `2m` cards can be reversed in `2m-1` moves (stated with the intermediate shape). -/
theorem rev_core (c : Nat) : ∀ (P T Q R : List Nat), P.length = T.length + 1 → Q.length + P.length = m →
    R.length = Q.length →
    Reach m (2 * T.length + 1) (P ++ Q ++ c :: R ++ T) (Q ++ T.reverse ++ c :: P.reverse ++ R) := by
  intro P
  induction P with
  | nil => intro T Q R h; simp at h
  | cons p P ih =>
    intro T Q R h1 h2 h3
    simp only [List.length_cons] at h1 h2
    -- first `p` jumps to the right over `P ++ Q ++ [c]`
    have s1 : Reach m 1 (p :: P ++ Q ++ c :: R ++ T) (P ++ Q ++ [c] ++ p :: (R ++ T)) := by
      refine ((Reach.refl _).jR 1 [] (P ++ Q ++ [c]) (R ++ T) p (by simp; omega)).cast (by omega) ?_ ?_ <;> simp
    rcases List.eq_nil_or_concat T with rfl | ⟨T', t, rfl⟩
    · have : P = [] := List.length_eq_zero_iff.1 (by simpa using h1)
      subst this
      simpa using s1
    · simp only [List.concat_eq_append] at *
      simp only [List.length_append, List.length_cons, List.length_nil] at h1
      rw [show R ++ (T' ++ [t]) = R ++ T' ++ [t] by simp] at s1
      -- then `t` jumps to the left over `[c] ++ p :: R ++ T'`
      have s2 := ((s1.to (b := P ++ Q ++ (c :: p :: R ++ T') ++ t :: []) (by simp)).jL 1 (P ++ Q) (c :: p :: R ++ T') [] t
        (by simp; omega)).to (b := P ++ (Q ++ [t]) ++ c :: (p :: R) ++ T') (by simp)
      have s3 := ih T' (Q ++ [t]) (p :: R) (by omega) (by simp; omega) (by simp; omega)
      exact (s2.trans s3).cast (by simp; omega) (by simp) (by simp)

/-- **Any** list of `2m` cards can be reversed in `2m-1` moves. -/
theorem rev2m (hm : 1 ≤ m) (V : List Nat) (h : V.length = 2 * m) : Reach m (2 * m - 1) V V.reverse := by
  have h1 : (V.take m).length = m := by rw [List.length_take]; omega
  match hd : V.drop m with
  | [] => have := congrArg List.length hd; rw [List.length_drop] at this; simp at this; omega
  | c :: T =>
    have h2 := congrArg List.length hd
    rw [List.length_drop, List.length_cons] at h2
    have := rev_core (m := m) c (V.take m) T [] [] (by omega) (by simpa using h1) rfl
    have e : V = V.take m ++ c :: T := by rw [← hd, List.take_append_drop]
    refine this.cast (by omega) (by simpa using e.symm) ?_
    conv => rhs; rw [e]
    simp

end Win
