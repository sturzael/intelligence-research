import Near3
/-! # The diameter for every window length `k = m+1 ≥ 3` and every large `n` -/
namespace Win
variable {m : Nat}

theorem Par.strip {A V B : List Nat} (hm : 1 ≤ m) (hc : Clean A V B) (hV : V.length = 2 * m)
    (hp : Par m (A ++ V ++ B)) : Par m (A ++ B) := by
  intro h0
  have h1 := hp h0
  have h2 := strip_inv hc
  have h3 := strip_cost hm A.length B.length
  have h4 : m * (2 * A.length + 2 * B.length + 2 * m - 1) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
  rw [hV] at h2; omega

/-- Strip clean runs until the rest is small or has enough noninversions. -/
theorem reduce (hm : 2 ≤ m) : ∃ K, ∀ (n : Nat) (l : List Nat), l.length = n → l.Nodup → Par m l →
    (∃ N, Sorts m N l ∧ m * N ≤ tri l.length) ∨ ninv l ≤ K := by
  obtain ⟨N1, h1⟩ := sparse hm
  refine ⟨tri N1, ?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l hl hn hp
    by_cases hs : l.length < N1
    · have := inv_add_ninv hn
      have := tri_mono (Nat.le_of_lt hs)
      exact .inr (by omega)
    by_cases hs2 : l.length ≤ 4 * m * (ninv l + 1)
    · exact .inl (h1 l (by omega) hn hp hs2)
    obtain ⟨A, V, B, rfl, hV, hc⟩ := exists_clean l hn (ninv l) (2 * m) (Nat.le_refl _) (by
      have e1 : (2 * ninv l + 1) * (2 * m) = 4 * (m * ninv l) + 2 * m := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm (ninv l), Nat.mul_comm (ninv l)]; omega
      have e2 : 4 * m * (ninv l + 1) = 4 * (m * ninv l) + 4 * m := by rw [Nat.mul_succ, Nat.mul_assoc]
      omega)
    have hlen := clean_len (A := A) (V := V) (B := B)
    rcases ih _ (by omega) (A ++ B) rfl (clean_nodup hn) (hp.strip (by omega) hc hV) with ⟨N, h2, h3⟩ | h2
    · refine .inl ⟨_, strip_sorts (by omega) hc hV h2, ?_⟩
      rw [hlen, tri_add, Nat.mul_add, strip_cost (by omega), hV, List.length_append] at *
      omega
    · exact .inr (by rw [strip_ninv hc hn]; exact h2)

/-- Arrangements with boundedly many noninversions have the least cost that inversions and residues allow. -/
theorem near2 (hm : 2 ≤ m) (K : Nat) : ∃ s, ∀ l : List Nat, s ≤ l.length → l.Nodup → ninv l ≤ K →
    ∀ j, j < m → m ∣ inv l + 2 * j → ∃ N, Sorts m N l ∧ m * N = inv l + 2 * j := by
  let w := (2 * K + 1) * (2 * m)
  obtain ⟨s', hs'⟩ := near1 hm (2 * w)
  obtain ⟨s, hs1, hs⟩ : ∃ s, 1 ≤ s ∧ s' ≤ s := ⟨s' + 1, by omega, by omega⟩
  have hw : w = (2 * K + 1) * (2 * m) := rfl
  clear_value w
  refine ⟨(2 * K + 1) * s, ?_⟩
  have key : ∀ (n : Nat) (A Z B : List Nat), A.length + B.length = n → s ≤ Z.length → Clean A Z B →
      (A ++ Z ++ B).Nodup → ninv (A ++ Z ++ B) ≤ K → ∀ j, j < m → m ∣ inv (A ++ Z ++ B) + 2 * j →
      ∃ N, Sorts m N (A ++ Z ++ B) ∧ m * N = inv (A ++ Z ++ B) + 2 * j := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro A Z B hab hz hc hn hk j hj hd
      -- one strip
      have strip : ∀ A1 V B1 : List Nat, A ++ Z ++ B = A1 ++ V ++ B1 → V.length = 2 * m → Clean A1 V B1 →
          (∀ hd' : m ∣ inv (A1 ++ B1) + 2 * j, ∃ N, Sorts m N (A1 ++ B1) ∧ m * N = inv (A1 ++ B1) + 2 * j) →
          ∃ N, Sorts m N (A ++ Z ++ B) ∧ m * N = inv (A ++ Z ++ B) + 2 * j := by
        intro A1 V B1 e hV hc1 h
        have h1 := strip_inv hc1
        have h2 := strip_cost (m := m) (by omega) A1.length B1.length
        rw [hV] at h1
        rw [e] at hd ⊢
        obtain ⟨N, h3, h4⟩ := h (by
          rw [show inv (A1 ++ V ++ B1) + 2 * j =
            (inv (A1 ++ B1) + 2 * j) + m * (2 * A1.length + 2 * B1.length + 2 * m - 1) by omega] at hd
          exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).2 hd)
        exact ⟨_, strip_sorts (by omega) hc1 hV h3, by rw [Nat.mul_add, h4]; omega⟩
      have hn1 := List.nodup_append.1 hn
      have hn2 := List.nodup_append.1 hn1.1
      have hk1 := ninv_append_le (A ++ Z) B
      have hk2 := ninv_append_le A Z
      by_cases hA : w ≤ A.length
      · obtain ⟨A1, V, A2, rfl, hV, hcV⟩ := exists_clean A hn2.1 K (2 * m) (by omega) (by omega)
        simp only [List.length_append] at hab
        have e : A1 ++ V ++ A2 ++ Z ++ B = A1 ++ V ++ (A2 ++ Z ++ B) := by simp
        have e' : A1 ++ (A2 ++ Z ++ B) = A1 ++ A2 ++ Z ++ B := by simp
        have hzz : ∀ v ∈ V, ∀ b ∈ Z ++ B, b < v := by
          intro v hv b hb
          rcases List.mem_append.1 hb with h | h
          · exact hc.lt v (by simp [hv]) b h
          · have h6 := hn1.2.2 v (by simp [hv]) b h
            obtain ⟨z, t, rfl⟩ := split_cons Z (by omega)
            exact Nat.lt_trans (hc.gt z (by simp) b h) (hc.lt v (by simp [hv]) z (by simp))
        have hc1 : Clean A1 V (A2 ++ Z ++ B) := ⟨hcV.lt, by
          intro v hv b hb
          rw [List.append_assoc] at hb
          rcases List.mem_append.1 hb with h | h
          · exact hcV.gt v hv b h
          · exact hzz v hv b h, hcV.dec⟩
        have hn' := clean_nodup (e ▸ hn)
        refine strip A1 V _ e hV hc1 (fun hd' => ?_)
        rw [e'] at hd' hn' ⊢
        exact ih (A1.length + A2.length + B.length) (by omega) (A1 ++ A2) Z B (by simp) hz
          ⟨fun a ha => hc.lt a (by simp at ha ⊢; rcases ha with h | h <;> simp [h]), hc.gt, hc.dec⟩ hn'
          (by have := strip_ninv hc1 (e ▸ hn); rw [e', ← e] at this; omega) j hj hd'
      by_cases hB : w ≤ B.length
      · obtain ⟨B1, V, B2, rfl, hV, hcV⟩ := exists_clean B hn1.2.1 K (2 * m) (by omega) (by omega)
        simp only [List.length_append] at hab
        have e : A ++ Z ++ (B1 ++ V ++ B2) = A ++ Z ++ B1 ++ V ++ B2 := by simp
        have e' : A ++ Z ++ B1 ++ B2 = A ++ Z ++ (B1 ++ B2) := by simp
        have hc1 : Clean (A ++ Z ++ B1) V B2 := ⟨by
          intro a ha v hv
          rcases List.mem_append.1 ha with h | h
          · rcases List.mem_append.1 h with h' | h
            · obtain ⟨z, t, rfl⟩ := split_cons Z (by omega)
              exact Nat.lt_trans (hc.gt z (by simp) v (by simp [hv])) (hc.lt a h' z (by simp))
            · exact hc.gt a h v (by simp [hv])
          · exact hcV.lt a h v hv, hcV.gt, hcV.dec⟩
        have hn' := clean_nodup (e ▸ hn)
        refine strip _ V _ e hV hc1 (fun hd' => ?_)
        rw [e'] at hd' hn' ⊢
        exact ih (A.length + (B1.length + B2.length)) (by omega) A Z (B1 ++ B2) (by simp) hz
          ⟨hc.lt, fun v hv b hb => hc.gt v hv b (by simp at hb ⊢; rcases hb with h | h <;> simp [h]), hc.dec⟩ hn'
          (by have := strip_ninv hc1 (e ▸ hn); rw [e', ← e] at this; omega) j hj hd'
      exact hs' A Z B (by omega) (by omega) hc hn j hj hd
  intro l hl hn hk j hj hd
  obtain ⟨A, Z, B, rfl, h1, h2⟩ := exists_clean l hn K s hk hl
  exact key _ A Z B rfl (by omega) h2 hn hk j hj hd

/-! ## The value -/

/-- `⌈(n(n-1)/2 - 1)/m⌉`, plus one if `m` is odd (that is, if `k = m+1` is even). -/
def U (m n : Nat) : Nat := (n * (n - 1) / 2 - 1 + (m - 1)) / m + m % 2

theorem tri_eq (n : Nat) : n * (n - 1) / 2 = tri n := by
  have := two_tri n
  cases n with
  | zero => rfl
  | succ n =>
    have e : (n + 1) * (n + 1 - 1) + (n + 1) = (n + 1) * (n + 1) := by rw [Nat.add_sub_cancel, ← Nat.mul_succ]
    omega

theorem tri_pos {n : Nat} (h : 2 ≤ n) : 1 ≤ tri n := tri_mono h

/-- choice of the number of wrong crossings -/
theorem choose_j (hm : 2 ≤ m) (i : Nat) (hp : m % 2 = 0 → i % 2 = 0) :
    ∃ j, j < m ∧ m ∣ i + 2 * j ∧ (m % 2 = 0 → 2 * j + 2 ≤ m) := by
  have hd := Nat.div_add_mod i m
  have hr := Nat.mod_lt i (show m > 0 by omega)
  generalize i / m = q at *
  generalize i % m = r at *
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h1 := hp h
    have h2 : m * q % 2 = 0 := by rw [Nat.mul_mod, h]; simp
    by_cases h0 : r = 0
    · exact ⟨0, by omega, ⟨q, by omega⟩, by omega⟩
    · exact ⟨(m - r) / 2, by omega, ⟨q + 1, by rw [Nat.mul_succ]; omega⟩, by omega⟩
  · by_cases h0 : r = 0
    · exact ⟨0, by omega, ⟨q, by omega⟩, by omega⟩
    · by_cases h1 : r % 2 = 1
      · exact ⟨(m - r) / 2, by omega, ⟨q + 1, by rw [Nat.mul_succ]; omega⟩, by omega⟩
      · exact ⟨(2 * m - r) / 2, by omega, ⟨q + 2, by rw [Nat.mul_add]; omega⟩, by omega⟩

/-- **Upper bound.** -/
theorem upper (hm : 2 ≤ m) : ∃ n0, ∀ l : List Nat, n0 ≤ l.length → l.Nodup → Par m l →
    ∃ N, N ≤ U m l.length ∧ Sorts m N l := by
  obtain ⟨K, h1⟩ := reduce hm
  obtain ⟨s, h2⟩ := near2 hm K
  refine ⟨s + 2, ?_⟩
  intro l hl hn hp
  have hC := tri_pos (show 2 ≤ l.length by omega)
  have hinv := inv_add_ninv hn
  unfold U; rw [tri_eq]
  generalize hT : tri l.length = C at *
  rcases h1 _ l rfl hn hp with ⟨N, h3, h4⟩ | h3
  · refine ⟨N, ?_, h3⟩
    have : N ≤ (C - 1 + (m - 1)) / m := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
      rw [hT] at h4
      cases N with
      | zero => omega
      | succ N =>
        by_cases hlt : m * (N + 1) < C
        · omega
        · omega
    omega
  · obtain ⟨j, h4, h5, h6⟩ := choose_j hm (inv l) hp
    obtain ⟨N, h7, h8⟩ := h2 l (by omega) hn h3 j h4 h5
    refine ⟨N, ?_, h7⟩
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have h9 := h6 h
      rw [h, Nat.add_zero, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]; omega
    · rw [h]
      have : N - 1 ≤ (C - 1 + (m - 1)) / m := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, Nat.mul_sub]; omega
      omega

/-- two arrangements with the most inversions -/
theorem extremal (n : Nat) (h : 2 ≤ n) : ∃ l0 l1 : List Nat, l0.Perm (List.range n) ∧ l1.Perm (List.range n) ∧
    inv l0 = tri n ∧ inv l1 + 1 = tri n := by
  have hr : ∀ n, inv (List.range n) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, inv_concat_top (fun y hy => List.mem_range.1 hy)]; exact ih
  have h0 : inv (List.range n).reverse = tri n := by
    rw [inv_reverse]
    have := inv_add_ninv (List.nodup_range (n := n))
    rw [hr, List.length_range] at this; omega
  have hp := List.reverse_perm (List.range n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e : (List.range (m + 2)).reverse = (m + 1) :: m :: (List.range m).reverse := by
    rw [List.range_succ, List.range_succ]; simp
  rw [e] at h0 hp
  refine ⟨_, m :: (m + 1) :: (List.range m).reverse, hp, (List.Perm.swap _ _ _).trans hp, h0, ?_⟩
  rw [← h0]
  simp only [inv, below, if_pos (show m < m + 1 by omega), if_neg (show ¬ m + 1 < m by omega)]
  omega

/-- **Lower bound**, for every `n ≥ 2`. -/
theorem lower_bound (hm : 2 ≤ m) (n : Nat) (h : 2 ≤ n) : ∃ l : List Nat, l.Perm (List.range n) ∧ Par m l ∧
    ∀ N, Sorts m N l → U m n ≤ N := by
  obtain ⟨l0, l1, p0, p1, h0, h1⟩ := extremal n h
  have hC := tri_pos h
  unfold U; rw [tri_eq]
  generalize tri n = C at *
  have hE : ∀ N, C - 1 ≤ m * N → (C - 1 + (m - 1)) / m ≤ N := by
    intro N hN
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm, Nat.mul_succ]; omega
  have key : ∀ l : List Nat, l.Perm (List.range n) → C - 1 ≤ inv l →
      (m % 2 = 0 → inv l % 2 = 0) → (m % 2 = 1 → (inv l + (C - 1 + (m - 1)) / m) % 2 = 1) →
      ∃ l : List Nat, l.Perm (List.range n) ∧ Par m l ∧
        ∀ N, Sorts m N l → (C - 1 + (m - 1)) / m + m % 2 ≤ N := by
    intro l hp hi h2 h3
    refine ⟨l, hp, h2, ?_⟩
    rintro N ⟨l', h4, h5⟩
    have h6 := reach_inv h4
    have h7 := h6.2.2 (hp.nodup_iff.2 List.nodup_range)
    have h8 := hE N (by omega)
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · omega
    · have h9 := h3 hm2
      have : m * N % 2 = N % 2 := by rw [Nat.mul_mod, hm2]; omega
      generalize (C - 1 + (m - 1)) / m = E at *
      have : N ≠ E := by rintro rfl; omega
      omega
  rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
  · by_cases hc : C % 2 = 0
    · exact key l0 p0 (by omega) (by omega) (by omega)
    · exact key l1 p1 (by omega) (by omega) (by omega)
  · by_cases hc : (C + (C - 1 + (m - 1)) / m) % 2 = 1
    · exact key l0 p0 (by omega) (by omega) (by omega)
    · exact key l1 p1 (by omega) (by omega) (by omega)

theorem pairwise_of_inv : ∀ l : List Nat, inv l = 0 → l.Pairwise (· ≤ ·) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons x l ih =>
    intro h
    simp only [inv] at h
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih (by omega)⟩
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
    rw [below_append] at h
    simp only [below] at h
    split at h <;> omega

theorem inv_range (n : Nat) : inv (List.range n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, inv_concat_top (fun y hy => List.mem_range.1 hy)]; exact ih

theorem sorts_iff {n N : Nat} {l : List Nat} (hp : l.Perm (List.range n)) :
    Sorts m N l ↔ Reach m N l (List.range n) := by
  constructor
  · rintro ⟨l', h1, h2⟩
    have : l' = List.range n := by
      refine List.Perm.eq_of_sorted (le := (· ≤ ·)) (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2)
        (pairwise_of_inv _ h2) (pairwise_of_inv _ (inv_range n)) (h1.perm.symm.trans hp)
    rw [← this]; exact h1
  · intro h; exact ⟨_, h, inv_range n⟩

/-! ## Main theorem -/

/-- `d` is the largest distance from the sorted arrangement among the arrangements of `n` cards that can be sorted at
all with rotations of `k` consecutive cards. -/
def IsDiameter (k n d : Nat) : Prop :=
  (∀ l : List Nat, l.Perm (List.range n) → (∃ N, Reach (k - 1) N l (List.range n)) →
    ∃ N, N ≤ d ∧ Reach (k - 1) N l (List.range n)) ∧
  (∃ l : List Nat, l.Perm (List.range n) ∧ (∃ N, Reach (k - 1) N l (List.range n)) ∧
    ∀ N, Reach (k - 1) N l (List.range n) → d ≤ N)

/-- **Main theorem.**  For every `k ≥ 3` and all large `n` the diameter is
`⌈(n(n-1)/2 - 1)/(k-1)⌉`, plus `1` if `k` is even. -/
theorem diameter (k : Nat) (hk : 3 ≤ k) : ∃ n0, ∀ n, n0 ≤ n →
    IsDiameter k n ((n * (n - 1) / 2 - 1 + (k - 2)) / (k - 1) + (k - 1) % 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨n0, h1⟩ := upper hm
  refine ⟨n0 + m + 2, fun n hn => ?_⟩
  have e : (n * (n - 1) / 2 - 1 + (m + 1 - 2)) / (m + 1 - 1) + (m + 1 - 1) % 2 = U m n := rfl
  rw [e]
  unfold IsDiameter
  rw [Nat.add_sub_cancel]
  have nod : ∀ l : List Nat, l.Perm (List.range n) → l.Nodup := fun l hp => hp.nodup_iff.2 List.nodup_range
  have len : ∀ l : List Nat, l.Perm (List.range n) → l.length = n := fun l hp => by simpa using hp.length_eq
  constructor
  · rintro l hp ⟨M, hM⟩
    have hpar : Par m l := Par.of_reach hM.symm List.nodup_range (fun _ => by rw [inv_range])
    obtain ⟨N, h2, h3⟩ := h1 l (by rw [len l hp]; omega) (nod l hp) hpar
    rw [len l hp] at h2
    exact ⟨N, h2, (sorts_iff hp).1 h3⟩
  · obtain ⟨l, hp, hpar, h2⟩ := lower_bound hm n (by omega)
    obtain ⟨N, _, h3⟩ := gen hm l (by rw [len l hp]; omega) (nod l hp) hpar
    exact ⟨l, hp, ⟨N, (sorts_iff hp).1 h3⟩, fun N h => h2 N ((sorts_iff hp).2 h)⟩

/-- Which arrangements can be sorted: all of them for even `k`, those with an even number of inversions for odd `k`. -/
theorem sortable_iff (k n : Nat) (hk : 3 ≤ k) (hn : k + 1 ≤ n) (l : List Nat) (hp : l.Perm (List.range n)) :
    (∃ N, Reach (k - 1) N l (List.range n)) ↔ (k % 2 = 1 → inv l % 2 = 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have nod : l.Nodup := hp.nodup_iff.2 List.nodup_range
  have len : l.length = n := by simpa using hp.length_eq
  constructor
  · rintro ⟨N, h⟩ h1
    exact Par.of_reach h.symm List.nodup_range (fun _ => by rw [inv_range]) (by omega)
  · intro h
    obtain ⟨N, _, h3⟩ := gen (m := m) (by omega) l (by omega) nod (fun h0 => h (by omega))
    exact ⟨N, (sorts_iff hp).1 h3⟩

/-- The value is `⌊n(n-1)/(2m)⌋` plus a term that depends only on `n(n-1)/2 mod m` and the parity of `m`. -/
theorem U_eq (hm : 2 ≤ m) (n : Nat) (hn : 2 ≤ n) :
    U m n = n * (n - 1) / 2 / m + (if 2 ≤ n * (n - 1) / 2 % m then 1 else 0) + m % 2 := by
  have hC := tri_pos hn
  unfold U; rw [tri_eq]
  generalize tri n = C at *
  have hd := Nat.div_add_mod C m
  have hr := Nat.mod_lt C (show m > 0 by omega)
  congr 1
  split
  · rw [Nat.div_eq_iff (by omega)]
    generalize C / m = q at *
    rw [Nat.add_mul, Nat.mul_comm q]; omega
  · rw [Nat.div_eq_iff (by omega)]
    generalize C / m = q at *
    rw [Nat.add_zero, Nat.mul_comm q]; omega

/-- **Periodicity.**  The period is `m = k-1` for even `k` and `2m` for odd `k`. -/
theorem period (hm : 2 ≤ m) (n p : Nat) (_ : 2 ≤ n) (hp : p = if m % 2 = 1 then m else 2 * m) :
    ((n + p) * (n + p - 1) / 2) % m = (n * (n - 1) / 2) % m := by
  rw [tri_eq, tri_eq, tri_add]
  have : m ∣ tri p + n * p := by
    split at hp
    · subst hp
      refine Nat.dvd_add ?_ (Nat.dvd_mul_left _ _)
      rename_i h
      have h1 := two_tri p
      refine ⟨(p - 1) / 2, ?_⟩
      obtain ⟨u, rfl⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by omega⟩
      have e : (2 * u + 1 - 1) / 2 = u := by omega
      rw [e]
      have e2 : (2 * u + 1) * (2 * u + 1) = 2 * ((2 * u + 1) * u) + (2 * u + 1) := by
        rw [Nat.mul_succ, Nat.mul_left_comm]
      omega
    · subst hp
      refine Nat.dvd_add ?_ (Nat.dvd_trans (Nat.dvd_mul_left m 2) (Nat.dvd_mul_left _ _))
      simpa using dvd_tri (m := m) 1
  obtain ⟨z, hz⟩ := this
  rw [Nat.add_assoc, hz, Nat.add_mul_mod_self_left]

end Win
