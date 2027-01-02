import Defs
/-! # Inversions -/
namespace Win
variable {m : Nat}

/-- Number of entries of `l` smaller than `x`. -/
def below (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: l => (if y < x then 1 else 0) + below x l
/-- Number of entries of `l` larger than `x`. -/
def above (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: l => (if x < y then 1 else 0) + above x l

/-- Number of inversions: pairs in the wrong order. -/
def inv : List Nat → Nat
  | [] => 0
  | x :: l => below x l + inv l
/-- Number of noninversions: pairs in the right order. -/
def ninv : List Nat → Nat
  | [] => 0
  | x :: l => above x l + ninv l

/-- `n(n-1)/2`. -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

theorem two_tri (n : Nat) : 2 * tri n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tri, Nat.add_mul, Nat.mul_add]; omega

theorem tri_add (a b : Nat) : tri (a + b) = tri a + tri b + a * b := by
  induction b with
  | zero => simp [tri]
  | succ b ih => rw [← Nat.add_assoc]; simp only [tri, ih, Nat.mul_add]; omega

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  obtain ⟨c, rfl⟩ := Nat.le.dest h
  rw [tri_add]; omega

/-- Inversions between two consecutive pieces. -/
def cross : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: l, l' => below x l' + cross l l'

theorem below_append (x : Nat) (a b : List Nat) : below x (a ++ b) = below x a + below x b := by
  induction a with
  | nil => simp [below]
  | cons y a ih => simp only [List.cons_append, below, ih]; omega
theorem above_append (x : Nat) (a b : List Nat) : above x (a ++ b) = above x a + above x b := by
  induction a with
  | nil => simp [above]
  | cons y a ih => simp only [List.cons_append, above, ih]; omega

theorem inv_append (a b : List Nat) : inv (a ++ b) = inv a + inv b + cross a b := by
  induction a with
  | nil => simp [inv, cross]
  | cons x a ih => simp only [List.cons_append, inv, cross, ih, below_append]; omega

theorem ninv_append_le (a b : List Nat) : ninv a + ninv b ≤ ninv (a ++ b) := by
  induction a with
  | nil => simp [ninv]
  | cons x a ih => simp only [List.cons_append, ninv, above_append]; omega

theorem ninv_concat (a : List Nat) (x : Nat) : ninv (a ++ [x]) = ninv a + below x a := by
  induction a with
  | nil => rfl
  | cons y a ih => simp only [List.cons_append, ninv, above_append, ih, above, below]; omega

theorem below_perm (x : Nat) {l l' : List Nat} (h : l.Perm l') : below x l = below x l' := by
  induction h with
  | nil => rfl
  | cons y _ ih => simp only [below, ih]
  | swap y z l => simp only [below]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cross_perm_right (a : List Nat) {b b' : List Nat} (h : b.Perm b') : cross a b = cross a b' := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [cross, ih, below_perm x h]

theorem cross_perm_left (b : List Nat) {a a' : List Nat} (h : a.Perm a') : cross a b = cross a' b := by
  induction h with
  | nil => rfl
  | cons y _ ih => simp only [cross, ih]
  | swap y z l => simp only [cross]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem below_all (x : Nat) (l : List Nat) (h : ∀ y ∈ l, y < x) : below x l = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have h1 := h y (by simp)
    simp only [below, if_pos h1, List.length_cons, ih (fun z hz => h z (by simp [hz]))]; omega
theorem below_none (x : Nat) (l : List Nat) (h : ∀ y ∈ l, x ≤ y) : below x l = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have h1 := h y (by simp)
    simp only [below, if_neg (Nat.not_lt_of_ge h1), ih (fun z hz => h z (by simp [hz]))]
theorem above_none (x : Nat) (l : List Nat) (h : ∀ y ∈ l, y ≤ x) : above x l = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have h1 := h y (by simp)
    simp only [above, if_neg (Nat.not_lt_of_ge h1), ih (fun z hz => h z (by simp [hz]))]

theorem cross_all (a b : List Nat) (h : ∀ x ∈ a, ∀ y ∈ b, y < x) : cross a b = a.length * b.length := by
  induction a with
  | nil => simp [cross]
  | cons x a ih =>
    simp only [cross, List.length_cons, Nat.add_mul, below_all x b (h x (by simp)),
      ih (fun z hz => h z (by simp [hz]))]; omega
theorem cross_none (a b : List Nat) (h : ∀ x ∈ a, ∀ y ∈ b, x ≤ y) : cross a b = 0 := by
  induction a with
  | nil => simp [cross]
  | cons x a ih =>
    simp only [cross, below_none x b (h x (by simp)), ih (fun z hz => h z (by simp [hz]))]

theorem below_add_above (x : Nat) (l : List Nat) (h : x ∉ l) : below x l + above x l = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    simp only [below, above, List.length_cons]
    split <;> split <;> omega

theorem inv_add_ninv {l : List Nat} (h : l.Nodup) : inv l + ninv l = tri l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.nodup_cons] at h
    have h1 := below_add_above x l h.1
    have h2 := ih h.2
    simp only [inv, ninv, List.length_cons, tri]; omega

theorem inv_reverse (l : List Nat) : inv l.reverse = ninv l := by
  have key : ∀ x (l : List Nat), cross l [x] = above x l := by
    intro x l
    induction l with
    | nil => rfl
    | cons y l ih => simp only [cross, ih, below, above]; omega
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons, inv_append, ih, cross_perm_left [x] (List.reverse_perm l), key]
    simp only [inv, ninv, below]; omega

theorem ninv_dec {l : List Nat} (h : l.Pairwise (· > ·)) : ninv l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    simp only [ninv, ih h.2, above_none x l (fun y hy => Nat.le_of_lt (h.1 y hy))]

theorem inv_dec {l : List Nat} (h : l.Pairwise (· > ·)) : inv l = tri l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    simp only [inv, ih h.2, below_all x l h.1, List.length_cons, tri]; omega

/-- Inversions when the middle piece is permuted. -/
theorem inv_ctx (u v : List Nat) {w w' : List Nat} (h : w.Perm w') :
    inv (u ++ w ++ v) + inv w' = inv (u ++ w' ++ v) + inv w := by
  simp only [inv_append]
  rw [cross_perm_right u h, cross_perm_left v (h.append_left u)]; omega

theorem below_le (x : Nat) (l : List Nat) : below x l ≤ l.length := by
  induction l with
  | nil => simp [below]
  | cons y l ih => simp only [below, List.length_cons]; split <;> omega

theorem cross_single (w : List Nat) (a : Nat) : cross w [a] = above a w := by
  induction w with
  | nil => rfl
  | cons y l ih => simp only [cross, ih, below, above]; omega

theorem above_le (x : Nat) (l : List Nat) : above x l ≤ l.length := by
  induction l with
  | nil => simp [above]
  | cons y l ih => simp only [above, List.length_cons]; split <;> omega

theorem move_inv {l l' : List Nat} (h : Move m l l') :
    inv l ≤ inv l' + m ∧ inv l' ≤ inv l + m ∧ (l.Nodup → (inv l + inv l' + m) % 2 = 0) := by
  have key : ∀ (u v w : List Nat) (a : Nat), w.length = m →
      inv (u ++ (a :: w) ++ v) ≤ inv (u ++ (w ++ [a]) ++ v) + m ∧
      inv (u ++ (w ++ [a]) ++ v) ≤ inv (u ++ (a :: w) ++ v) + m ∧
      ((u ++ (a :: w) ++ v).Nodup → (inv (u ++ (a :: w) ++ v) + inv (u ++ (w ++ [a]) ++ v) + m) % 2 = 0) := by
    intro u v w a hw
    have h1 := inv_ctx u v (List.perm_append_singleton a w).symm
    have h2 : inv (a :: w) = below a w + inv w := rfl
    have h3 : inv (w ++ [a]) = inv w + above a w := by rw [inv_append, cross_single]; simp [inv, below]
    have h4 := below_le a w
    have h5 := above_le a w
    refine ⟨by omega, by omega, fun hn => ?_⟩
    have hn := (List.nodup_append.1 (List.nodup_append.1 hn).1).2.1
    have := below_add_above a w (List.nodup_cons.1 hn).1
    omega
  cases h with
  | left u v w a h => exact key u v w a h
  | right u v w a h =>
    have := key u v w a h
    refine ⟨this.2.1, this.1, fun hn => ?_⟩
    have := this.2.2 ((Move.right u v w a h).perm.nodup hn)
    omega

theorem reach_inv {N : Nat} {l l' : List Nat} (h : Reach m N l l') :
    inv l ≤ inv l' + m * N ∧ inv l' ≤ inv l + m * N ∧ (l.Nodup → (inv l + inv l' + m * N) % 2 = 0) := by
  induction h with
  | refl l => refine ⟨by omega, by omega, fun _ => by omega⟩
  | step s _ ih =>
    have h1 := move_inv s
    rw [Nat.mul_succ]
    refine ⟨by omega, by omega, fun hn => ?_⟩
    have h2 := h1.2.2 hn
    have h3 := ih.2.2 (s.perm.nodup hn)
    omega

/-- `l` can be sorted in exactly `N` moves. -/
def Sorts (m N : Nat) (l : List Nat) : Prop := ∃ l', Reach m N l l' ∧ inv l' = 0

end Win
