import Peel
/-! # Clean runs: cards that are in no noninversion -/
namespace Win
variable {m : Nat}

/-- `V` is decreasing, smaller than everything before it and larger than everything after it. -/
structure Clean (A V B : List Nat) : Prop where
  lt : ∀ a ∈ A, ∀ v ∈ V, v < a
  gt : ∀ v ∈ V, ∀ b ∈ B, b < v
  dec : V.Pairwise (· > ·)

/-! ## Few noninversions give long clean runs -/

/-- `x` belongs to a noninversion of `l`. -/
def Bad (l : List Nat) (x : Nat) : Prop := ∃ y, (List.Sublist [x, y] l ∧ x < y) ∨ (List.Sublist [y, x] l ∧ y < x)

open Classical in
theorem count_bad : ∀ (l : List Nat), l.Nodup → l.countP (fun x => decide (Bad l x)) ≤ 2 * ninv l := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro hn
    rw [List.nodup_cons] at hn
    have h1 := ih hn.2
    have hab : ∀ l : List Nat, above x l = l.countP (fun y => decide (x < y)) := by
      intro l
      induction l with
      | nil => rfl
      | cons y l ih => simp only [above, ih, List.countP_cons, decide_eq_true_eq]; omega
    have h2 : l.countP (fun y => decide (Bad (x :: l) y)) ≤ above x l + l.countP (fun y => decide (Bad l y)) := by
      rw [hab]
      have : ∀ l' : List Nat, (∀ y ∈ l', y ∈ l) → l'.countP (fun y => decide (Bad (x :: l) y)) ≤
          l'.countP (fun y => decide (x < y)) + l'.countP (fun y => decide (Bad l y)) := by
        intro l'
        induction l' with
        | nil => simp
        | cons y l' ih =>
          intro hy
          have h3 := ih (fun z hz => hy z (by simp [hz]))
          have hyl : y ∈ l := hy y (by simp)
          have hyx : y ≠ x := fun e => hn.1 (e ▸ hyl)
          have key : Bad (x :: l) y → x < y ∨ Bad l y := by
            rintro ⟨z, ⟨h, hl⟩ | ⟨h, hl⟩⟩
            · cases h with
              | cons _ h => exact .inr ⟨z, .inl ⟨h, hl⟩⟩
              | cons₂ _ h => exact absurd rfl hyx
            · cases h with
              | cons _ h => exact .inr ⟨z, .inr ⟨h, hl⟩⟩
              | cons₂ _ h => exact .inl hl
          simp only [List.countP_cons, decide_eq_true_eq]
          by_cases hb : Bad (x :: l) y
          · rw [if_pos hb]
            rcases key hb with h | h
            · rw [if_pos h]; omega
            · rw [if_pos h]; omega
          · rw [if_neg hb]; omega
      exact this l (fun _ h => h)
    have h3 : (if Bad (x :: l) x then 1 else 0) ≤ above x l := by
      split
      · rename_i hb
        obtain ⟨z, ⟨h, hl⟩ | ⟨h, hl⟩⟩ := hb
        · have hz : z ∈ l := by
            cases h with
            | cons _ h => exact h.subset (by simp)
            | cons₂ _ h => exact h.subset (by simp)
          obtain ⟨a, b, rfl⟩ := List.append_of_mem hz
          rw [above_append]; simp only [above, if_pos hl]; omega
        · exfalso
          cases h with
          | cons _ h => exact hn.1 (h.subset (by simp))
          | cons₂ _ h => exact hn.1 (h.subset (by simp))
      · omega
    simp only [List.countP_cons, decide_eq_true_eq, ninv]
    omega

theorem pigeon (p : Nat → Bool) (g : Nat) : ∀ (c : Nat) (l : List Nat), l.countP p ≤ c → (c + 1) * g ≤ l.length →
    ∃ A V B, l = A ++ V ++ B ∧ V.length = g ∧ ∀ v ∈ V, p v = false := by
  intro c
  induction c with
  | zero =>
    intro l h1 h2
    obtain ⟨V, B, rfl, h3⟩ := split_at l g (by omega)
    refine ⟨[], V, B, rfl, h3, fun v hv => ?_⟩
    have := List.countP_eq_zero.1 (show (V ++ B).countP p = 0 by omega) v (by simp [hv])
    simpa using this
  | succ c ih =>
    intro l h1 h2
    rw [Nat.succ_mul] at h2
    obtain ⟨V, B, rfl, h3⟩ := split_at l g (by omega)
    by_cases h : V.countP p = 0
    · exact ⟨[], V, B, rfl, h3, fun v hv => by simpa using List.countP_eq_zero.1 h v hv⟩
    · rw [List.countP_append] at h1
      rw [List.length_append] at h2
      obtain ⟨A, V', B', rfl, h4, h5⟩ := ih B (by omega) (by omega)
      exact ⟨V ++ A, V', B', by simp, h4, h5⟩

theorem exists_clean (l : List Nat) (hn : l.Nodup) (K g : Nat) (hK : ninv l ≤ K) (hl : (2 * K + 1) * g ≤ l.length) :
    ∃ A V B, l = A ++ V ++ B ∧ V.length = g ∧ Clean A V B := by
  classical
  obtain ⟨A, V, B, rfl, h1, h2⟩ := pigeon (fun x => decide (Bad l x)) g (2 * K) l
    (Nat.le_trans (count_bad l hn) (by omega)) hl
  simp only [decide_eq_false_iff_not] at h2
  have hn1 := List.nodup_append.1 hn
  have hn2 := List.nodup_append.1 hn1.1
  refine ⟨A, V, B, rfl, h1, ?_, ?_, ?_⟩
  · intro a ha v hv
    have hs : List.Sublist [a, v] (A ++ V ++ B) :=
      ((List.singleton_sublist.2 ha).append (List.singleton_sublist.2 hv)).trans (List.sublist_append_left _ _)
    have h3 := hn2.2.2 a ha v hv
    have h4 : ¬ a < v := fun h => h2 v hv ⟨a, .inr ⟨hs, h⟩⟩
    omega
  · intro v hv b hb
    have hs : List.Sublist [v, b] (A ++ V ++ B) :=
      (List.singleton_sublist.2 (by simp [hv])).append (List.singleton_sublist.2 hb)
    have h3 := hn1.2.2 v (by simp [hv]) b hb
    have h4 : ¬ v < b := fun h => h2 v hv ⟨b, .inl ⟨hs, h⟩⟩
    omega
  · rw [List.pairwise_iff_forall_sublist]
    intro a b hab
    have hs : List.Sublist [a, b] (A ++ V ++ B) :=
      (hab.trans (List.sublist_append_right A V)).trans (List.sublist_append_left _ _)
    have ha : a ∈ V := hab.subset (by simp)
    have h3 : a ≠ b := by
      have := hab.nodup hn2.2.1
      simpa using this
    have h4 : ¬ a < b := fun h => h2 a ha ⟨b, .inl ⟨hs, h⟩⟩
    show b < a
    omega

/-! ## Stripping a clean run of `2m` cards -/

theorem block_pass (R : List Nat) (hR : R.length = 2 * m) : ∀ B : List Nat, Reach m (2 * B.length) (R ++ B) (B ++ R) := by
  intro B
  induction B with
  | nil => simpa using Reach.refl R
  | cons b B ih =>
    have s1 := (jumpL (m := m) b 2 R (by omega)).ctx [] B
    have s2 := ih.ctx [b] []
    exact ((s1.to (b := [b] ++ (R ++ B) ++ []) (by simp)).trans s2).cast (by simp; omega) (by simp) (by simp)

theorem sorted_split (v : Nat) : ∀ W : List Nat, inv W = 0 →
    W = W.filter (fun x => decide (x < v)) ++ W.filter (fun x => !decide (x < v)) := by
  intro W
  induction W with
  | nil => intro _; rfl
  | cons x W ih =>
    intro h
    simp only [inv] at h
    have h1 := ih (by omega)
    by_cases hx : x < v
    · simp only [List.filter_cons, hx, decide_true, if_true, Bool.not_true, List.cons_append,
        Bool.false_eq_true, if_false]
      exact congrArg (List.cons x) h1
    · have h2 : ∀ y ∈ W, ¬ y < x := by
        intro y hy hlt
        obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
        rw [below_append] at h; simp only [below, if_pos hlt] at h; omega
      have h3 : W.filter (fun x => decide (x < v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; have := h2 y hy; simp; omega
      rw [h3, List.nil_append] at h1
      simp only [List.filter_cons, hx, decide_false, Bool.not_false, if_true, h3]
      rw [← h1]; simp

theorem strip_inv {A V B : List Nat} (hc : Clean A V B) :
    inv (A ++ V ++ B) = inv (A ++ B) + tri V.length + (A.length + B.length) * V.length := by
  have h1 := cross_all A V hc.lt
  have h2 := cross_all V B hc.gt
  have h3 : cross (A ++ V) B = cross A B + cross V B := by
    induction A with
    | nil => simp [cross]
    | cons a A ih =>
      have := ih ⟨fun x hx => hc.lt x (by simp [hx]), hc.gt, hc.dec⟩ (cross_all A V (fun x hx => hc.lt x (by simp [hx])))
      simp only [List.cons_append, cross, this]; omega
  simp only [inv_append, h3, h1, h2, inv_dec hc.dec, Nat.add_mul]
  rw [Nat.mul_comm V.length]; omega

theorem clean_len {A V B : List Nat} : (A ++ V ++ B).length = (A ++ B).length + V.length := by
  simp only [List.length_append]; omega

theorem clean_nodup {A V B : List Nat} (hn : (A ++ V ++ B).Nodup) : (A ++ B).Nodup :=
  List.Sublist.nodup (by simp) hn

theorem strip_ninv {A V B : List Nat} (hc : Clean A V B) (hn : (A ++ V ++ B).Nodup) :
    ninv (A ++ V ++ B) = ninv (A ++ B) := by
  have h1 := inv_add_ninv hn
  have h2 := inv_add_ninv (clean_nodup hn)
  have h3 := strip_inv hc
  rw [clean_len, tri_add, List.length_append] at h1
  rw [List.length_append] at h2
  omega

theorem strip_sorts (hm : 1 ≤ m) {A V B : List Nat} (hc : Clean A V B) (hV : V.length = 2 * m) {N : Nat}
    (h : Sorts m N (A ++ B)) : Sorts m (N + (2 * A.length + 2 * B.length + 2 * m - 1)) (A ++ V ++ B) := by
  obtain ⟨W, h1, h2⟩ := h
  obtain ⟨v, V', hv⟩ := split_cons V (by omega)
  have hvV : v ∈ V := by simp [hv]
  have hW := sorted_split v W h2
  have hp := h1.perm
  have e1 : (W.filter (fun x => !decide (x < v))).length = A.length := by
    rw [← (hp.filter _).length_eq, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2]
    · simp
    · intro b hb; have := hc.gt v hvV b hb; simp; omega
    · intro a ha; have := hc.lt a ha v hvV; simp; omega
  have h3 : ∀ x ∈ W.filter (fun x => decide (x < v)), x ∈ B := by
    intro x hx
    rw [List.mem_filter] at hx
    rcases List.mem_append.1 (hp.mem_iff.2 hx.1) with h | h
    · have := hc.lt x h v hvV; have := hx.2; simp at this; omega
    · exact h
  have h4 : ∀ x ∈ W.filter (fun x => !decide (x < v)), x ∈ A := by
    intro x hx
    rw [List.mem_filter] at hx
    rcases List.mem_append.1 (hp.mem_iff.2 hx.1) with h | h
    · exact h
    · have := hc.gt v hvV x h; have := hx.2; simp at this; omega
  generalize W.filter (fun x => decide (x < v)) = W1 at *
  generalize W.filter (fun x => !decide (x < v)) = W2 at *
  subst hW
  have hR : V.reverse.length = 2 * m := by simpa using hV
  have s1 := (rev2m hm V hV).ctx A B
  have s2 := (block_pass V.reverse hR B).ctx A []
  have s3 := h1.ctx [] V.reverse
  have s4 := (block_pass V.reverse hR W2).symm.ctx W1 []
  have s := ((((s1.to (b := A ++ (V.reverse ++ B) ++ []) (by simp)).trans s2).to
    (b := [] ++ (A ++ B) ++ V.reverse) (by simp)).trans s3).to (b := W1 ++ (W2 ++ V.reverse) ++ []) (by simp)
  refine ⟨W1 ++ V.reverse ++ W2, (s.trans s4).cast (by omega) rfl (by simp), ?_⟩
  rw [inv_append] at h2
  have e2 : inv V.reverse = 0 := by rw [inv_reverse, ninv_dec hc.dec]
  rw [inv_append, inv_append, e2, cross_none W1 V.reverse, cross_none]
  · omega
  · intro x hx y hy
    rcases List.mem_append.1 hx with hx | hx
    · exact Nat.le_of_lt (Nat.lt_trans (hc.gt v hvV x (h3 x hx)) (hc.lt y (h4 y hy) v hvV))
    · exact Nat.le_of_lt (hc.lt y (h4 y hy) x (by simpa using hx))
  · intro x hx y hy
    exact Nat.le_of_lt (hc.gt y (by simpa using hy) x (h3 x hx))

/-- the cost of a strip is exactly (inversions removed)/m -/
theorem strip_cost (hm : 1 ≤ m) (a b : Nat) :
    m * (2 * a + 2 * b + 2 * m - 1) = tri (2 * m) + (a + b) * (2 * m) := by
  have h := two_tri (2 * m)
  have e1 : (a + b) * (2 * m) = m * (2 * a + 2 * b) := by
    rw [← Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm (a + b), Nat.mul_left_comm]
  have e2 : 2 * m * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc _ _ _
  have e3 : m * (2 * a + 2 * b + 2 * m - 1) = m * (2 * a + 2 * b) + m * (2 * m - 1) := by
    rw [show 2 * a + 2 * b + 2 * m - 1 = (2 * a + 2 * b) + (2 * m - 1) by omega, Nat.mul_add m]
  have e4 : m * (2 * m - 1) + m = m * (2 * m) := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

end Win
