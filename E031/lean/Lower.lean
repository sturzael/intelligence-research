import Defs
/-! # Lower bound: inversions and parity -/
namespace Cyc

/-- Number of entries of `l` smaller than `x`. -/
def below (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: l => (if y < x then 1 else 0) + below x l

/-- Number of inversions: pairs in the wrong order. -/
def inv : List Nat → Nat
  | [] => 0
  | x :: l => below x l + inv l

theorem below_perm (x : Nat) {l l' : List Nat} (h : l.Perm l') : below x l = below x l' := by
  induction h with
  | nil => rfl
  | cons y _ ih => simp only [below, ih]
  | swap y z l => simp only [below]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

/-- Rotating the first four entries changes the inversion number by at most 3. -/
theorem inv_rot_le (a b c d : Nat) (v : List Nat) :
    inv (b :: c :: d :: a :: v) ≤ inv (a :: b :: c :: d :: v) + 3 ∧
    inv (a :: b :: c :: d :: v) ≤ inv (b :: c :: d :: a :: v) + 3 := by
  have one : ∀ x y : Nat, (if x < y then 1 else 0) ≤ 1 := by intro x y; split <;> omega
  have h1 := one a b; have h2 := one a c; have h3 := one a d
  have h4 := one b a; have h5 := one c a; have h6 := one d a
  simp only [inv, below]
  constructor <;> omega

/-- ... and for distinct entries by an odd number. -/
theorem inv_rot_odd (a b c d : Nat) (v : List Nat) (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d) :
    (inv (b :: c :: d :: a :: v) + inv (a :: b :: c :: d :: v)) % 2 = 1 := by
  simp only [inv, below]
  rcases Nat.lt_or_gt_of_ne hb with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hc with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hd with h3 | h3 <;>
    simp only [h1, h2, h3, Nat.not_lt_of_gt h1, Nat.not_lt_of_gt h2, Nat.not_lt_of_gt h3, if_true, if_false] <;>
    omega

theorem inv_prefix (u : List Nat) {l l' : List Nat} (h : l.Perm l') :
    inv (u ++ l') + inv l = inv (u ++ l) + inv l' := by
  induction u with
  | nil => simp only [List.nil_append]; omega
  | cons x u ih =>
    have := below_perm x (List.Perm.append_left u h)
    simp only [List.cons_append, inv]; omega

theorem move_inv_le {l l' : List Nat} (h : Move l l') : inv l ≤ inv l' + 3 := by
  have hp := h
  cases h with
  | left u v a b c d =>
    have h1 := inv_prefix u (Move.left [] v a b c d).perm
    have h2 := inv_rot_le a b c d v
    simp only [List.nil_append] at h1; omega
  | right u v a b c d =>
    have h1 := inv_prefix u (Move.right [] v a b c d).perm
    have h2 := inv_rot_le d a b c v
    simp only [List.nil_append] at h1; omega

theorem move_inv_odd {l l' : List Nat} (h : Move l l') (hn : l.Nodup) : (inv l + inv l') % 2 = 1 := by
  cases h with
  | left u v a b c d =>
    have h1 := inv_prefix u (Move.left [] v a b c d).perm
    have hn := (List.nodup_append.1 hn).2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    have h2 := inv_rot_odd a b c d v hn.1.1 hn.1.2.1 hn.1.2.2.1
    simp only [List.nil_append] at h1; omega
  | right u v a b c d =>
    have h1 := inv_prefix u (Move.right [] v a b c d).perm
    have hn := (List.nodup_append.1 hn).2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    have h2 := inv_rot_odd d a b c v (Ne.symm hn.1.2.2.1) (Ne.symm hn.2.1.2.1) (Ne.symm hn.2.2.1.1)
    simp only [List.nil_append] at h1; omega

theorem reach_inv {k : Nat} {l l' : List Nat} (h : Reach k l l') (hn : l.Nodup) :
    inv l ≤ inv l' + 3 * k ∧ (inv l + inv l' + k) % 2 = 0 := by
  induction h with
  | refl l => constructor <;> omega
  | step m _ ih =>
    have h1 := move_inv_le m
    have h2 := move_inv_odd m hn
    have h3 := ih (m.perm.nodup hn)
    constructor <;> omega

theorem below_of_lt (x : Nat) (l : List Nat) (h : ∀ y ∈ l, y < x) : below x l = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have h1 := h y (by simp)
    have h2 := ih (fun z hz => h z (by simp [hz]))
    simp only [below, if_pos h1, List.length_cons, h2]; omega

theorem below_of_ge (x : Nat) (l : List Nat) (h : ∀ y ∈ l, x ≤ y) : below x l = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have h1 := h y (by simp)
    have h2 := ih (fun z hz => h z (by simp [hz]))
    simp only [below, if_neg (Nat.not_lt_of_ge h1), h2]

theorem inv_range' (n : Nat) : ∀ s, inv (List.range' s n) = 0 := by
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [List.range'_succ]
    have : below s (List.range' (s + 1) n) = 0 :=
      below_of_ge _ _ (fun y hy => by have := List.mem_range'_1.1 hy; omega)
    simp only [inv, this, ih]

theorem inv_range (n : Nat) : inv (List.range n) = 0 := by
  rw [List.range_eq_range']; exact inv_range' n 0

/-- `n-1, n-2, ..., 2` followed by `1, 0` (`b = false`) or by `0, 1` (`b = true`). -/
def hard (b : Bool) : Nat → List Nat
  | 0 => if b then [0, 1] else [1, 0]
  | n + 1 => (n + 2) :: hard b n

theorem hard_perm (b : Bool) (n : Nat) : IsPerm (n + 2) (hard b n) := by
  induction n with
  | zero => cases b <;> unfold IsPerm <;> decide
  | succ n ih =>
    unfold IsPerm at *
    rw [show n + 1 + 2 = (n + 2) + 1 from rfl, List.range_succ]
    exact (List.Perm.cons (n + 2) ih).trans (List.perm_append_singleton _ _).symm

theorem hard_inv (b : Bool) (n : Nat) :
    2 * (inv (hard b n) + (if b then 1 else 0)) = (n + 2) * (n + 1) := by
  induction n with
  | zero => cases b <;> decide
  | succ n ih =>
    have hp := hard_perm b n
    have hl : (hard b n).length = n + 2 := by simpa using hp.length_eq
    have hb : below (n + 2) (hard b n) = n + 2 := by
      rw [below_of_lt _ _ (fun y hy => List.mem_range.1 (hp.mem_iff.1 hy)), hl]
    simp only [hard, inv, hb]
    have : (n + 1 + 2) * (n + 1 + 1) = (n + 2) * (n + 1) + 2 * (n + 2) := by
      rw [show n + 1 + 2 = (n + 1) + 2 from rfl, Nat.add_mul, Nat.mul_comm (n + 1) (n + 1 + 1)]
    omega

/-- **Lower bound.**  Some permutation cannot be sorted in `n(n-1)/6` moves. -/
theorem lower (n : Nat) (h : 2 ≤ n) : ∃ l, IsPerm n l ∧ ¬ Sortable n (n * (n - 1) / 6) l := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  have key : ∀ b j, Reach j (hard b m) (List.range (m + 2)) →
      inv (hard b m) ≤ 3 * j ∧ (inv (hard b m) + j) % 2 = 0 := by
    intro b j hr
    have hn : (hard b m).Nodup := (hard_perm b m).nodup_iff.2 List.nodup_range
    have := reach_inv hr hn
    rw [inv_range] at this
    constructor <;> omega
  by_cases hT : ((m + 2) * (m + 1)) % 6 = 0
  · refine ⟨hard true m, hard_perm _ _, ?_⟩
    rintro ⟨j, hj, hr⟩
    have h1 := key _ _ hr
    have h2 := hard_inv true m
    simp only [if_true] at h2
    omega
  · refine ⟨hard false m, hard_perm _ _, ?_⟩
    rintro ⟨j, hj, hr⟩
    have h1 := key _ _ hr
    have h2 := hard_inv false m
    simp only [Bool.false_eq_true, if_false] at h2
    omega

end Cyc
