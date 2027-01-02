import Printed
/-! With shares that are multiples of 1/2 the check with `d + 1 = 3` machines always finds the fault. Lean 4.24.0, no Mathlib. -/
namespace Wide
variable {n gap : Nat} {A : Alg}
/-- **No algorithm of this language with shares 0 and 1/2 only solves consensus with 3 machines, or with 5 or more.** (With 4 machines `odd 2` does.) -/
theorem halves (L : Legal 2 A) (hg : gap ≤ 1) (h : n = 3 ∨ 5 ≤ n) : ¬ Solves gap 2 n A := by
  intro s
  rcases h with rfl | h
  · have f : Fit 2 3 A.two0 := fit_small (Nat.le_refl _) (L.two0_le L.r0)
    have two := two_of_solves f L hg s; have one := one_of_solves f L hg s
    have ir := L.ir_lt; have o := one A.ir ir; have od := L.one_le ir
    obtain ⟨k0, k1, k2, _, _, hk⟩ := both (R := A.rule 0) (l := (A.always 0).lv) f (L.lv_le L.r0) ⟨one 0 L.r0, L.one_le L.r0⟩ ⟨two, L.two_le L.r0⟩
    have hk0 := hk _ (mix_inp (Nat.le_of_lt k2))
    have op : ∀ k, k ≤ 2 → A.open_ 2 3 k := fun k kd => Or.inr (Or.inl (by have := L.two0_le L.r0; omega))
    have nd : ∀ k, k ≤ 2 → need 2 3 k ≤ 3 := fun k kd => by rw [need_small kd]; omega
    refine not_solves_of_split (by omega) L hg ?_ s
    by_cases tw : ∀ m, 1 ≤ m → m < A.ir → 1 ≤ (A.rule m).two
    · have kd : max (A.rule A.ir).one (A.always A.ir).lv ≤ 2 := Nat.max_le.2 ⟨od, L.lv_le ir⟩
      exact ⟨_, _, _, first_mix f L two one (Nat.le_max_left _ _) (Nat.le_max_right _ _) kd tw hk0.1 hk0.2,
        (finish f L two one (again f L two one (Nat.le_trans o (Nat.le_max_left _ _)) kd (op _ kd) (mix_inp (nd _ kd)))).choose_spec⟩
    · simp only [Classical.not_forall] at tw; obtain ⟨m, m1, m2, m3⟩ := tw
      obtain ⟨j, ⟨j1, j2, j3⟩, mn⟩ := least_num (P := fun m => 1 ≤ m ∧ m < A.ir ∧ ¬ 1 ≤ (A.rule m).two) ⟨m, m1, m2, m3⟩
      have so := (soft (l := (A.always j).lv) f (L.lv_le (by omega)) ⟨one j (by omega), L.one_le (by omega)⟩ (fun c => j3 c.2.1) (Or.inr fun c => by omega) (mix_pat (n := 3) (k := 2) (by omega))).1 rfl
      have re := reach_mix f j1 (fun m h => L.lv_le (by omega)) (fun m _ h => L.always_free m (by omega)) (fun m a h => ⟨⟨one m (by omega), L.one_le (by omega)⟩,
        Classical.byContradiction fun c => (by have := mn m ⟨a, by omega, c⟩; omega), L.two_le (by omega)⟩) hk0.1 hk0.2 (pat 3 2 (some 1) (some 0)) fun p => by by_cases c : p.val < 2 <;> simp [pat, c]
      refine ⟨_, _, _, first_few f L two one j2 re so.1 so.2, (finish f L two one ?_).choose_spec⟩
      rcases Nat.le_total k0 (need 2 3 (A.rule A.ir).one) with c | c
      · rw [Nat.max_eq_left c]; exact again f L two one o od (op _ od) (mix_inp (nd _ od))
      · rw [Nat.max_eq_right c]; exact hk0.1
  · exact no_halves L ((solves_iff_good (by omega) L hg h).1 s)
theorem halves_four : Solves gap 2 4 (odd 2) := odd_works (Nat.le_refl _) (by omega) (Or.inl rfl)
end Wide
