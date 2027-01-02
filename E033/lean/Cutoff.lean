import Suff
import Hang
/-!
The characterisation, and how many machines must be checked. Lean 4.24.0, no Mathlib.
-/
set_option linter.unusedSectionVars false
namespace Wide
variable {d n : Nat} {A : Alg}

/-- A list of phases that contains the special ones in order keeps all promises. -/
theorem fair_of (hn : 0 < n) (L : Legal d A) {gap : Nat} (hg : gap ≤ 1) {W : Nat → Nat → Net} {τ : Nat → Nat} (hW : ∀ t, W t = A.always ∨ ∃ j, j < A.k ∧ W t = A.special j)
    (hτ : ∀ i, i < A.k → W (τ i) = A.special i) (mono : ∀ i, τ i + 1 ≤ τ (i + 1)) (R : Run d n A) (k : ∀ t, R.keeps (W t) t) : R.fair gap := by
  refine ⟨fun t m hm => ?_, τ, fun i hi => by rw [← hτ i hi]; exact k _, fun i _ => by have := mono i; omega⟩
  have h := k t m hm
  rcases hW t with e | ⟨j, hj, e⟩
  · rw [e] at h; exact h
  · rw [e] at h; exact (net_ok hn).2 ⟨fun p => Nat.le_trans (L.lv_mono hj hm) (((net_ok hn).1 h).1 p), fun c => by rw [L.always_free m hm] at c; cases c⟩
theorem levels (L : Legal d A) {W : Nat → Nat → Net} (hW : ∀ t, W t = A.always ∨ ∃ j, j < A.k ∧ W t = A.special j) (t : Nat) : ∀ m, m < A.r → (W t m).lv ≤ d := fun m hm => by
  rcases hW t with e | ⟨j, hj, e⟩ <;> rw [e]
  · exact L.lv_le hm
  · exact L.sp_le hj hm

/-- Two bad phases in a row refute agreement. -/
theorem not_solves_of_split (n2 : 2 ≤ n) (L : Legal d A) {gap : Nat} (hg : gap ≤ 1)
    (h : ∃ i i' i'' : Fin n → Nat, Phase d A A.always i i' (pat n 1 (some 1) none) ∧ Phase d A A.always i' i'' fun _ => some 0) : ¬ Solves gap d n A := by
  have hn : 0 < n := by omega
  obtain ⟨i, i', i'', p1, p2⟩ := h
  let W : Nat → Nat → Net := fun t => if 2 ≤ t ∧ t - 2 < A.k then A.special (t - 2) else A.always
  have hW : ∀ t, W t = A.always ∨ ∃ j, j < A.k ∧ W t = A.special j := fun t => by
    by_cases c : 2 ≤ t ∧ t - 2 < A.k
    · exact Or.inr ⟨t - 2, c.2, if_pos c⟩
    · exact Or.inl (if_neg c)
  have w0 : W 0 = A.always := if_neg (by omega)
  have w1 : W 1 = A.always := if_neg (by omega)
  obtain ⟨R, r0, hR⟩ := run_of (d := d) (A := A) W (fun t x x' o => (t = 0 → x = i → x' = i' ∧ o = pat n 1 (some 1) none) ∧ (t = 1 → x = i' → o = fun _ => some 0)) (fun t x => by
    by_cases c0 : t = 0 ∧ x = i
    · obtain ⟨rfl, rfl⟩ := c0; exact ⟨_, _, by rw [w0]; exact p1, fun _ _ => ⟨rfl, rfl⟩, fun h => by omega⟩
    by_cases c1 : t = 1 ∧ x = i'
    · obtain ⟨rfl, rfl⟩ := c1; exact ⟨_, _, by rw [w1]; exact p2, fun h => by omega, fun _ _ => rfl⟩
    obtain ⟨x', o, h⟩ := phase_any hn L (levels L hW t) x
    exact ⟨x', o, h, fun a b => absurd ⟨a, b⟩ c0, fun a b => absurd ⟨a, b⟩ c1⟩) i
  have q0 := (hR 0).2.1 rfl r0
  have q1 := (hR 1).2.2 rfl q0.1
  have fair := fair_of hn L hg (τ := fun i => i + 2) hW (fun i hi => if_pos ⟨Nat.le_add_left 2 i, hi⟩) (fun i => by show i + 2 + 1 ≤ i + 1 + 2; omega) R fun t => (hR t).1
  intro s
  have := (s R fair).1 ⟨0, hn⟩ ⟨1, n2⟩ 1 0 ⟨0, by rw [q0.2]; simp [pat], fun s h => by omega⟩ ⟨1, by rw [q1], fun s h => by rw [show s = 0 by omega, q0.2]; simp [pat]⟩
  omega

/-- Three phases for every special phase: one to prepare, the special one, one to go back. -/
def blocks (A : Alg) (t : Nat) : Nat → Net := if t % 3 = 1 ∧ t / 3 < A.k then A.special (t / 3) else A.always
theorem blocks_ok (A : Alg) (t : Nat) : blocks A t = A.always ∨ ∃ j, j < A.k ∧ blocks A t = A.special j := by
  by_cases c : t % 3 = 1 ∧ t / 3 < A.k
  · exact Or.inr ⟨t / 3, c.2, if_pos c⟩
  · exact Or.inl (if_neg c)
/-- Silent phases in a row refute termination. -/
theorem not_solves_of_quiet (hn : 0 < n) (L : Legal d A) {gap : Nat} (hg : gap ≤ 1) (Inv : Nat → (Fin n → Nat) → Prop) {i : Fin n → Nat} (h0 : Inv 0 i)
    (h : ∀ t x, Inv t x → ∃ x', Inv (t + 1) x' ∧ Quiet d A (blocks A t) x x') : ¬ Solves gap d n A := by
  obtain ⟨R, r0, hR⟩ := run_of (d := d) (A := A) (blocks A) (fun t x x' o => Inv t x → Inv (t + 1) x' ∧ o = fun _ => none) (fun t x => by
    by_cases c : Inv t x
    · obtain ⟨x', a, b⟩ := h t x c; exact ⟨x', _, b, fun _ => ⟨a, rfl⟩⟩
    · obtain ⟨x', o, b⟩ := phase_any hn L (levels L (blocks_ok A) t) x; exact ⟨x', o, b, fun a => absurd a c⟩) i
  have inv : ∀ t, Inv t (R.input t) := fun t => by
    induction t with
    | zero => rw [r0]; exact h0
    | succ t ih => exact ((hR t).2 ih).1
  have fair := fair_of hn L hg (τ := fun i => 3 * i + 1) (blocks_ok A) (fun i hi => by
    have a : (3 * i + 1) / 3 = i := by omega
    show blocks A (3 * i + 1) = _; unfold blocks; rw [a]; exact if_pos ⟨by omega, hi⟩) (fun i => by show 3 * i + 1 + 1 ≤ 3 * (i + 1) + 1; omega) R fun t => (hR t).1
  intro s
  obtain ⟨v, t, e, _⟩ := (s R fair).2 ⟨0, hn⟩
  rw [((hR t).2 (inv t)).2] at e; cases e

/-- Without a unifier before or with a decider there is a point before which no special phase is a unifier and after which none is a decider. -/
theorem cut_point (U D : Nat → Prop) (h : ∀ i j, i ≤ j → U i → ¬ D j) : ∀ k, ∃ c, c ≤ k ∧ (∀ i, i < c → ¬ U i) ∧ ∀ i, c ≤ i → i < k → ¬ D i
  | 0 => ⟨0, Nat.le_refl _, fun _ h => by omega, fun _ _ h => by omega⟩
  | k + 1 => by
    by_cases dk : D k
    · exact ⟨k + 1, Nat.le_refl _, fun i hi u => h i k (by omega) u dk, fun i a b => by omega⟩
    · obtain ⟨c, a, b, e⟩ := cut_point U D h k
      refine ⟨c, by omega, b, fun i hi hk => ?_⟩
      by_cases ik : i = k
      · rw [ik]; exact dk
      · exact e i hi (by omega)

section
variable (f : Fit d n A.two0) (L : Legal d A) {gap : Nat} (hg : gap ≤ 1)
include f L hg

theorem two_of_solves (s : Solves gap d n A) : 1 ≤ (A.rule 0).two := by
  have hn : 0 < n := by have := f.more; omega
  have n3 := f.two
  refine Classical.byContradiction fun c => not_solves_of_quiet hn L hg (fun _ x => x = inp n 1) rfl (fun t x hx => ⟨x, hx, ?_⟩) s
  subst hx
  have m := mix_inp (n := n) (k := 1) (by omega)
  refine quiet_early hn L (levels L (blocks_ok A) t) L.ir0 .refl (can_none_two hn (v := 1) (w := 0) (a := 1) (b := n - 1) (c := 0) (by omega) (by rw [m.1]; exact Nat.le_refl _) (by rw [m.2]; exact Nat.le_refl _)
    (Nat.zero_le _) (Nat.le_refl _) (by omega) (line_none.2 (Or.inl (by omega))) ?_)
  rw [Nat.add_zero, show 1 + (n - 1) = n by omega, slot_n hn]; exact levels L (blocks_ok A) t 0 L.r0
theorem one_of_solves (s : Solves gap d n A) : ∀ i, i < A.r → 1 ≤ (A.rule i).one := by
  have hn : 0 < n := by have := f.more; omega
  refine fun i hi => Classical.byContradiction fun c => ?_
  obtain ⟨j, ⟨j1, j2⟩, mn⟩ := least_num (P := fun m => m < A.r ∧ ¬ 1 ≤ (A.rule m).one) ⟨i, hi, c⟩
  refine not_solves_of_quiet hn L hg (fun _ x => x = fun _ => 1) rfl (fun t x hx => ⟨x, hx, ?_⟩) s
  subst hx
  have lw := levels L (blocks_ok A) t
  rcases quiet_solo hn L lw 1 j1 (fun m h => Classical.byContradiction fun c => by have := mn m ⟨by omega, c⟩; omega)
    (solo_blank hn L (by have := f.more; omega) f.pos (lw j j1) fun c => j2 c.1) (s := 0) (Nat.zero_le _) (Nat.zero_le _) .refl with q | q <;> exact q

/-- **An algorithm that is not good fails** with `n` machines. -/
theorem good_of_solves (pl : 2 * d ≤ n ∨ A.plain) (s : Solves gap d n A) : A.good d := by
  have hn : 0 < n := by have := f.more; omega
  have n3 := f.two
  have two := two_of_solves f L hg s
  have one := one_of_solves f L hg s
  have sa : A.safe d := Classical.byContradiction fun c => not_solves_of_split (by omega) L hg (can_disagree f L two one pl c) s
  refine ⟨sa, Classical.byContradiction fun nT => ?_⟩
  obtain ⟨c, ck, cu, cd⟩ := cut_point (fun i => i < A.k ∧ A.unifier d (A.special i)) (fun j => j < A.k ∧ A.decider (A.special j)) (fun i j ij u v => nT ⟨i, j, ij, v.1, u.2, v.2⟩) A.k
  have st : ∀ q, ∃ b, q < c → n ≤ 2 * b ∧ b < n ∧ Can d (A.rule 0) (A.always 0).lv (fun p => some (inp n b p)) (some 0) ∧ Can d (A.rule 0) (A.always 0).lv (fun p => some (inp n b p)) (some 1) ∧
      Quiet d A (A.special q) (inp n b) (inp n b) := fun q => by
    by_cases h : q < c
    · obtain ⟨b, hb⟩ := stay f L one two sa.smor (fun i hi => pl.imp id fun p j hj => (p i hi).2 j hj) (q := q) (by omega) fun u => cu q h ⟨by omega, u⟩
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨V, hV⟩ := Classical.axiomOfChoice st
  have base := half_can f L one two sa.smor (Nat.le_refl _) (L.lv_le L.r0)
  have sh : A.fits d (A.rule A.ir).one ∨ A.steady d := sa.share.imp id (·.1)
  have mv := @move d n A f L one two sh
  -- without a decider at the end, the permanent promise is no decider either
  have alw : c < A.k → ¬ A.decider A.always := fun h de => cd (A.k - 1) (by omega) (by omega) ⟨by omega, fun i hi => ⟨(de i hi).1, Nat.le_trans (de i hi).2 (L.lv_mono (by omega) hi)⟩⟩
  refine not_solves_of_quiet hn L hg (fun t x => (t / 3 < c ∧ x = inp n (if t % 3 = 0 then (n + 1) / 2 else V (t / 3))) ∨ (c ≤ t / 3 ∧ (c = A.k ∧ x = inp n ((n + 1) / 2) ∨ c < A.k ∧ Heavy x)))
    (i := if 0 < c ∨ c = A.k then inp n ((n + 1) / 2) else inp n (n - 1)) ?_ (fun t x h => ?_) s
  · by_cases h : 0 < c
    · left; rw [if_pos (Or.inl h)]; exact ⟨by omega, rfl⟩
    · by_cases h' : c = A.k
      · right; rw [if_pos (Or.inr h')]; exact ⟨by omega, Or.inl ⟨h', rfl⟩⟩
      · right; rw [if_neg (by omega)]; exact ⟨by omega, Or.inr ⟨by omega, Or.inl rfl⟩⟩
  · rcases h with ⟨tc, rfl⟩ | ⟨tc, ⟨ek, rfl⟩ | ⟨lk, hx⟩⟩
    · obtain ⟨v1, v2, v3, v4, v5⟩ := hV (t / 3) tc
      have r : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases r with r | r | r
      · have e : (t + 1) / 3 = t / 3 := by omega
        have b : blocks A t = A.always := if_neg (by omega)
        refine ⟨inp n (V (t / 3)), Or.inl ⟨by omega, by rw [if_neg (by omega), e]⟩, ?_⟩
        rw [b, if_pos r]; exact mv (by omega) (by omega) v1 v2 base.1 base.2
      · have e : (t + 1) / 3 = t / 3 := by omega
        have b : blocks A t = A.special (t / 3) := if_pos ⟨r, by omega⟩
        refine ⟨inp n (V (t / 3)), Or.inl ⟨by omega, by rw [if_neg (by omega), e]⟩, ?_⟩
        rw [b, if_neg (by omega)]; exact v5
      · have e : (t + 1) / 3 = t / 3 + 1 := by omega
        have b : blocks A t = A.always := if_neg (by omega)
        rw [b, if_neg (by omega)]
        by_cases l : t / 3 + 1 < c
        · exact ⟨_, Or.inl ⟨by omega, by rw [if_pos (by omega)]⟩, mv v1 v2 (by omega) (by omega) v3 v4⟩
        by_cases l' : c = A.k
        · exact ⟨_, Or.inr ⟨by omega, Or.inl ⟨l', rfl⟩⟩, mv v1 v2 (by omega) (by omega) v3 v4⟩
        · exact ⟨_, Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl rfl⟩⟩, mv v1 v2 (by omega) (by omega) v3 v4⟩
    · have b : blocks A t = A.always := if_neg (by omega)
      rw [b]; exact ⟨_, Or.inr ⟨by omega, Or.inl ⟨ek, rfl⟩⟩, mv (by omega) (by omega) (by omega) (by omega) base.1 base.2⟩
    · obtain ⟨x', h1, h2⟩ := heavy_quiet f L one (levels L (blocks_ok A) t) (w := blocks A t) (by
        by_cases e : t % 3 = 1 ∧ t / 3 < A.k
        · rw [show blocks A t = A.special (t / 3) from if_pos e]; exact fun de => cd _ tc e.2 ⟨e.2, de⟩
        · rw [show blocks A t = A.always from if_neg e]; exact alw lk) hx
      exact ⟨x', Or.inr ⟨by omega, Or.inr ⟨lk, h1⟩⟩, h2⟩
end

/-! ### The theorems -/

/-- **Characterisation.** With any number `n ≥ 2d + 1` of machines, an algorithm solves consensus exactly if its text is good. -/
theorem solves_iff_good (hd : 1 ≤ d) (L : Legal d A) {gap : Nat} (hg : gap ≤ 1) (h : 2 * d + 1 ≤ n) : Solves gap d n A ↔ A.good d :=
  ⟨good_of_solves (fit_large hd (by omega) (Or.inl h)) L hg (Or.inl (by omega)), fun g => solves_of_good L g gap (by omega)⟩

/-- **Cutoff.** If an algorithm solves consensus with one number `N ≥ 2d + 1` of machines, for instance with `2d + 1`, it does with every number. -/
theorem cutoff (hd : 1 ≤ d) (L : Legal d A) {gap N : Nat} (hg : gap ≤ 1) (hN : 2 * d + 1 ≤ N) (s : Solves gap d N A) : ∀ n, 1 ≤ n → Solves gap d n A :=
  fun _ hn => solves_of_good L ((solves_iff_good hd L hg hN).1 s) gap hn

/-- **Cutoff 2d** if, as in the 2017 language, half of the lowest `mult` share of the first round is a multiple of 1/d
(and that share is not below the permanent promise, the paper's Assumption 1 for the first round). -/
theorem cutoff_even (hd : 2 ≤ d) (L : Legal d A) (ev : (A.rule 0).two % 2 = 1) (as : (A.always 0).lv ≤ (A.rule 0).two) {gap N : Nat} (hg : gap ≤ 1) (hN : 2 * d ≤ N) (s : Solves gap d N A) :
    ∀ n, 1 ≤ n → Solves gap d n A :=
  fun _ hn => solves_of_good L (good_of_solves (fit_large (by omega) (by omega) (Or.inr ⟨hN, by rw [Alg.two0, Nat.max_eq_left as]; exact ev⟩)) L hg (Or.inl hN) s) gap hn

/-- **Cutoff d + 1** for algorithms in which no round before the new input combines a promise "more than 0", a line "only one value, from more than 0" and a lowest line "several values, from more than 1/d". -/
theorem cutoff_plain (hd : 2 ≤ d) (L : Legal d A) (pl : A.plain) {gap : Nat} (hg : gap ≤ 1) (s : Solves gap d (d + 1) A) : ∀ n, 1 ≤ n → Solves gap d n A :=
  fun _ hn => solves_of_good L (good_of_solves (fit_small hd (L.two0_le L.r0)) L hg (Or.inr pl) s) gap hn

/-- The definitions are not empty: every algorithm has runs that keep all promises, from any inputs. -/
theorem run_exists (L : Legal d A) (hn : 0 < n) {gap : Nat} (hg : gap ≤ 1) (i : Fin n → Nat) : ∃ R : Run d n A, R.fair gap ∧ R.input 0 = i := by
  obtain ⟨R, r0, hR⟩ := run_of (d := d) (A := A) (blocks A) (fun _ _ _ _ => True) (fun t x => by
    obtain ⟨x', o, b⟩ := phase_any hn L (levels L (blocks_ok A) t) x; exact ⟨x', o, b, trivial⟩) i
  exact ⟨R, fair_of hn L hg (τ := fun i => 3 * i + 1) (blocks_ok A) (fun i hi => by
    have a : (3 * i + 1) / 3 = i := by omega
    show blocks A (3 * i + 1) = _; unfold blocks; rw [a]; exact if_pos ⟨by omega, hi⟩) (fun i => by show 3 * i + 1 + 1 ≤ 3 * (i + 1) + 1; omega) R fun t => (hR t).1, r0⟩
end Wide
