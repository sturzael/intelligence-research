import Reach
/-! Building blocks for bad runs. Lean 4.24.0, no Mathlib. -/
namespace Wide
variable {d n : Nat} {R : Rule} {x y : Fin n → Vote} {A : Alg} {w : Nat → Net} {M : Nat}

/-! ### Patterns -/
theorem count_first {k : Nat} (h : k ≤ n) : count (fun p : Fin n => decide (p.val < k)) = k := by
  induction n generalizing k with
  | zero => simp [count]; omega
  | succ n ih => cases k with
    | zero => simp [count]
    | succ k => rw [count_succ]; have := ih (k := k) (by omega); simp [this]; omega
/-- The first `k` machines hold `u`, the others `u'`. -/
def pat (n k : Nat) (u u' : Vote) : Fin n → Vote := fun p => if p.val < k then u else u'
theorem num_pat {k : Nat} {u u' : Vote} (h : k ≤ n) (ne : u ≠ u') : num (pat n k u u') u = k ∧ num (pat n k u u') u' = n - k ∧ ∀ z, z ≠ u → z ≠ u' → num (pat n k u u') z = 0 := by
  have a : num (pat n k u u') u = k := by
    refine (count_congr fun p => ?_).trans (count_first h)
    by_cases c : p.val < k <;> simp [pat, c, Ne.symm ne]
  have b : num (pat n k u u') u + num (pat n k u u') u' = n := by
    have := count_not fun p => pat n k u u' p == u
    rw [show num (pat n k u u') u' = count fun p => !(pat n k u u' p == u) from count_congr fun p => by
      by_cases c : p.val < k <;> simp [pat, c, ne, Ne.symm ne]]
    exact this
  refine ⟨a, by omega, fun z h1 h2 => count_zero.2 fun p => ?_⟩
  by_cases c : p.val < k <;> simp [pat, c, Ne.symm h1, Ne.symm h2]
theorem num_const (u : Vote) : num (fun _ : Fin n => u) u = n := by simp [num, count_true]

/-! ### Rounds where all machines do the same -/
theorem slot_n (hn : 0 < n) : slot d n n = d := slot_all hn
theorem reach_none (hn : 0 < n) {i j : Nat} (ij : i ≤ j) (lw : ∀ m, m < j → (w m).lv ≤ d) : Reach d A w i (fun _ : Fin n => none) j fun _ => none := by
  induction ij with
  | refl => exact .refl
  | @step j _ ih =>
    refine (ih fun m h => lw m (by omega)).step (goes_const hn (can_none_one hn (v := 0) (w := 1) (a := 0) (c := n) (by omega) (Nat.zero_le _) (by rw [num_const]; exact Nat.le_refl _) ?_ ?_))
    · rw [slot_zero hn]; omega
    · rw [Nat.zero_add, slot_n hn]; exact lw j (Nat.lt_succ_self _)
theorem reach_all (hn : 0 < n) {i j : Nat} (v : Nat) (ij : i ≤ j) (lw : ∀ m, m < j → (w m).lv ≤ d) (one : ∀ m, i ≤ m → m < j → 1 ≤ (A.rule m).one ∧ (A.rule m).one ≤ d) :
    Reach d A w i (fun _ : Fin n => some v) j fun _ => some v := by
  induction ij with
  | refl => exact .refl
  | @step j ij ih =>
    have o := one j ij (Nat.lt_succ_self _)
    refine (ih (fun m h => lw m (by omega)) fun m a b => one m a (by omega)).step (goes_const hn (can_one hn (v := v) (w := v + 1) (a := n) (c := 0) (by omega) (by rw [num_const]; exact Nat.le_refl _) (Nat.zero_le _) o.1 ?_ ?_))
    · rw [slot_n hn]; exact o.2
    · rw [Nat.add_zero, slot_n hn]; exact lw j (Nat.lt_succ_self _)

/-- From a field that can give `v` or nothing, every pattern of `v` and nothing can be reached. -/
theorem reach_some_none (f : d + 1 ≤ n) (hd : 0 < d) {i j : Nat} (v : Nat) (ij : i < j) (lw : ∀ m, m < j → (w m).lv ≤ d) (fr : ∀ m, i ≤ m → m < j → (w m).same = false)
    (one : ∀ m, i < m → m < j → 1 ≤ (A.rule m).one ∧ (A.rule m).one ≤ d) (c1 : Can d (A.rule i) (w i).lv x (some v)) (c2 : Can d (A.rule i) (w i).lv x none) :
    ∀ y, (∀ p, y p = some v ∨ y p = none) → Reach d A w i x j y := by
  have hn : 0 < n := by omega
  induction ij with
  | refl => exact fun y hy => .one (goes_free hn (fr i (Nat.le_refl _) (Nat.lt_succ_self _)) fun p => by rcases hy p with h | h <;> rw [h] <;> assumption)
  | @step j ij ih =>
    intro y hy
    obtain ⟨o1, o2⟩ := one j ij (Nat.lt_succ_self _)
    have top := need_top f hd; have le := need_mono (d := d) (n := n) o2; have pos := need_pos (d := d) (n := n) o1
    have lwj := lw j (Nat.lt_succ_self _)
    obtain ⟨n1, n2, _⟩ := num_pat (n := n) (k := need d n (A.rule j).one) (u := some v) (u' := none) (by omega) (by simp)
    refine (ih (fun m h => lw m (by omega)) (fun m a b => fr m a (by omega)) (fun m a b => one m a (by omega)) (pat n (need d n (A.rule j).one) (some v) none) fun p => ?_).step
      (goes_free hn (fr j (by have : i.succ ≤ j := ij; omega) (Nat.lt_succ_self _)) fun p => ?_)
    · by_cases c : p.val < need d n (A.rule j).one <;> simp [pat, c]
    · rcases hy p with h | h <;> rw [h]
      · refine can_one hn (w := v + 1) (a := need d n (A.rule j).one) (c := n - need d n (A.rule j).one) (by omega) (by omega) (by omega) o1 (slot_need hn hd _) ?_
        rw [show need d n (A.rule j).one + (n - need d n (A.rule j).one) = n by omega, slot_n hn]; exact lwj
      · refine can_none_one hn (v := v) (w := v + 1) (a := need d n (A.rule j).one - 1) (c := n - need d n (A.rule j).one) (by omega) (by omega) (by omega)
          (fun c => by have := (need_le hn hd).1 c.2; omega) ((need_le hn hd).2 ?_)
        have := need_mono (d := d) (n := n) lwj; omega

/-! ### Zeros and ones -/
/-- `k` machines hold 1 and all others 0. -/
def Mix (k : Nat) (x : Fin n → Vote) : Prop := num x (some 1) = k ∧ num x (some 0) = n - k
theorem mix_pat {k : Nat} (h : k ≤ n) : Mix k (pat n k (some 1) (some 0)) := by have := num_pat (n := n) h (u := some 1) (u' := some 0) (by simp); exact ⟨this.1, this.2.1⟩

/-- No fault of rounding: a promise "more than 0", a `uni` line "more than 0" and a lowest `mult` line "more than 1/d" don't meet in one round. -/
def Rule.plain (R : Rule) (l : Nat) : Prop := ¬ (l = 1 ∧ R.one = 1 ∧ R.two = 2)

/-- If the promise doesn't reach the `mult` lines, a mixed field can give nothing. -/
theorem can_blank (f : Fit d n M) {k l : Nat} (m : Mix k x) (k1 : 1 ≤ k) (k2 : k < n) (ld : l ≤ d) (h : l < R.two) (pl : 2 * d ≤ n ∨ R.plain l) : Can d R l x none := by
  have hn : 0 < n := by have := f.more; omega
  have hd := f.pos
  have top := need_top f.more hd; have le := need_mono (d := d) (n := n) ld
  have mixed : ∀ s, 2 ≤ s → s ≤ n → l ≤ slot d n s → slot d n s < R.two → Can d R l x none := fun s s2 sn a b => by
    obtain ⟨a', b', e, h1, h2, h3, h4⟩ : ∃ a b, a + b = s ∧ 1 ≤ a ∧ 1 ≤ b ∧ a ≤ k ∧ b ≤ n - k :=
      if c : s ≤ k then ⟨s - 1, 1, by omega⟩ else ⟨min k (s - 1), s - min k (s - 1), by omega⟩
    exact can_none_two hn (v := 1) (w := 0) (c := 0) (by omega) (by rw [m.1]; exact h3) (by rw [m.2]; exact h4) (Nat.zero_le _) h1 h2 (by rw [e]; exact line_none.2 (Or.inr b)) (by rw [e]; exact a)
  have sl := slot_need_eq (d := d) (n := n) (by have := f.more; omega) hd l
  by_cases l2 : 2 ≤ need d n l
  · exact mixed _ l2 (by omega) (by omega) (by omega)
  by_cases l0 : l = 0
  · exact can_none_one hn (v := 1) (w := 0) (a := 0) (c := 0) (by omega) (Nat.zero_le _) (Nat.zero_le _) (by rw [slot_zero hn]; omega) (by omega)
  have l1 : l = 1 := Nat.le_antisymm (Nat.le_of_not_lt fun c => by
    have := need_mono (d := d) (n := n) (a := 2) c; have := need_next (d := d) (n := n) (by have := f.more; omega) hd 1; have := need_pos (d := d) (n := n) (Nat.le_refl 1); simp only [Nat.reduceAdd] at *; omega) (by omega)
  have s1 : slot d n 1 = 1 := by have := slot_need_eq (d := d) (n := n) (by have := f.more; omega) hd 1; simpa [need] using this
  have s2 : slot d n 2 ≤ 2 := by have : slot d n 2 ≤ slot d n 1 + slot d n 1 := slot_add hn 1 1; omega
  have s21 : slot d n 1 ≤ slot d n 2 := slot_mono (by omega)
  by_cases one : 2 ≤ R.one
  · exact can_none_one hn (v := 1) (w := 0) (a := 1) (c := 0) (by omega) (by rw [m.1]; exact k1) (Nat.zero_le _) (by omega) (by simp only [Nat.add_zero]; omega)
  by_cases z : R.one = 0
  · exact can_none_one hn (v := 1) (w := 0) (a := 1) (c := 0) (by omega) (by rw [m.1]; exact k1) (Nat.zero_le _) (by omega) (by simp only [Nat.add_zero]; omega)
  refine mixed 2 (Nat.le_refl _) (by have := f.two; omega) (by omega) ?_
  rcases pl with pl | pl
  · have : ¬ 2 ≤ slot d n 2 := fun c => by have := (lt_slot hn).1 c; omega
    omega
  · have : R.two ≠ 2 := fun c => pl ⟨l1, by omega, c⟩
    omega

/-- For every round with both kinds of line there is a mixture that can give 0 and can give 1. -/
theorem both (f : Fit d n M) {l : Nat} (ld : l ≤ d) (one : 1 ≤ R.one ∧ R.one ≤ d) (two : 1 ≤ R.two ∧ R.two ≤ d) :
    ∃ k, 1 ≤ k ∧ k < n ∧ n ≤ 2 * k ∧ (k = n - 1 ∧ (∃ s, 2 ≤ s ∧ s ≤ n ∧ l ≤ slot d n s ∧ R.line (slot d n s) = some .min) ∨ 2 * k ≤ n + 1 ∧ R.line d = some .smor) ∧
      ∀ x : Fin n → Vote, Mix k x → Can d R l x (some 0) ∧ Can d R l x (some 1) := by
  have hn : 0 < n := by have := f.more; omega
  have hd := f.pos; have n3 := f.two
  have sd : slot d n (n - 1) = d := Nat.le_antisymm (slot_le hn (by omega)) ((need_le hn hd).2 (by have := need_top f.more hd; omega))
  by_cases h : ∃ s, 2 ≤ s ∧ s ≤ n ∧ l ≤ slot d n s ∧ R.line (slot d n s) = some .min
  · refine ⟨n - 1, by omega, by omega, by omega, Or.inl ⟨rfl, h⟩, fun x m => ?_⟩
    obtain ⟨s, s2, sn, ls, hs⟩ := h
    refine ⟨can_two hn (v := 0) (w := 1) (a := 1) (b := s - 1) (by omega) (by rw [m.2]; omega) (by rw [m.1]; omega) (by omega) (by omega)
      (by rw [show 1 + (s - 1) = s by omega]; exact hs) (by rw [show 1 + (s - 1) = s by omega]; exact ls) (by show 0 < 1; omega), ?_⟩
    exact can_one hn (v := 1) (w := 0) (a := n - 1) (c := 0) (by omega) (by rw [m.1]; exact Nat.le_refl _) (Nat.zero_le _) one.1 (by rw [sd]; exact one.2) (by rw [Nat.add_zero, sd]; exact ld)
  · have ln : ∀ s, n - 1 ≤ s → s ≤ n → R.line (slot d n s) = some .smor := fun s a b => by
      have e : slot d n s = d := Nat.le_antisymm (slot_le hn b) (Nat.le_trans (Nat.le_of_eq sd.symm) (slot_mono a))
      obtain ⟨o, ho⟩ := line_some two.1 (show R.two ≤ slot d n s by rw [e]; exact two.2)
      cases o with
      | smor => exact ho
      | min => exact absurd ⟨s, by omega, b, by rw [e]; exact ld, ho⟩ h
    have sn : slot d n n = d := slot_all hn
    have l1 := ln (n - 1) (Nat.le_refl _) (by omega); have l2 := ln n (by omega) (Nat.le_refl _)
    have go : ∀ {a b v w : Nat} {x : Fin n → Vote}, v ≠ w → a ≤ num x (some v) → b ≤ num x (some w) → 1 ≤ a → 1 ≤ b → n - 1 ≤ a + b → a + b ≤ n → (b < a ∨ (a = b ∧ v < w)) → Can d R l x (some v) :=
      fun {a b v w x} ne h1 h2 h3 h4 h5 h6 h7 => can_two hn ne h1 h2 h3 h4 (ln _ h5 h6) (by rw [Nat.le_antisymm (slot_le hn h6) (Nat.le_trans (Nat.le_of_eq sd.symm) (slot_mono h5))]; exact ld) h7
    refine ⟨(n + 1) / 2, by omega, by omega, by omega, Or.inr ⟨by omega, by rw [← sn]; exact l2⟩, fun x m => ⟨?_, ?_⟩⟩
    · exact go (v := 0) (w := 1) (a := n / 2) (b := n / 2) (by omega) (by rw [m.2]; omega) (by rw [m.1]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases Nat.mod_two_eq_zero_or_one n with e | e
      · exact go (v := 1) (w := 0) (a := n / 2) (b := n / 2 - 1) (by omega) (by rw [m.1]; omega) (by rw [m.2]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact go (v := 1) (w := 0) (a := (n + 1) / 2) (b := n / 2) (by omega) (by rw [m.1]; omega) (by rw [m.2]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- If every round has both kinds of line, every pattern of zeros and ones can be reached. -/
theorem reach_mix (f : Fit d n M) {i j : Nat} (ij : i < j) (lw : ∀ m, m < j → (w m).lv ≤ d) (fr : ∀ m, i ≤ m → m < j → (w m).same = false)
    (one : ∀ m, i < m → m < j → (1 ≤ (A.rule m).one ∧ (A.rule m).one ≤ d) ∧ 1 ≤ (A.rule m).two ∧ (A.rule m).two ≤ d)
    (c0 : Can d (A.rule i) (w i).lv x (some 0)) (c1 : Can d (A.rule i) (w i).lv x (some 1)) :
    ∀ y, (∀ p, y p = some 1 ∨ y p = some 0) → Reach d A w i x j y := by
  have hn : 0 < n := by have := f.more; omega
  induction ij with
  | refl => exact fun y hy => .one (goes_free hn (fr i (Nat.le_refl _) (Nat.lt_succ_self _)) fun p => by rcases hy p with h | h <;> rw [h] <;> assumption)
  | @step j ij ih =>
    intro y hy
    obtain ⟨o1, o2⟩ := one j ij (Nat.lt_succ_self _)
    obtain ⟨k, k1, k2, _, _, hk⟩ := both f (lw j (Nat.lt_succ_self _)) o1 o2
    have c := hk _ (mix_pat (Nat.le_of_lt k2))
    refine (ih (fun m h => lw m (by omega)) (fun m a b => fr m a (by omega)) (fun m a b => one m a (by omega)) (pat n k (some 1) (some 0)) fun p => ?_).step
      (goes_free hn (fr j (by have : i.succ ≤ j := ij; omega) (Nat.lt_succ_self _)) fun p => ?_)
    · by_cases c : p.val < k <;> simp [pat, c]
    · rcases hy p with h | h <;> rw [h]; exact c.2; exact c.1

/-- **A round that is not firm** can turn a mixture into ones and blanks. -/
theorem soft (f : Fit d n M) {l : Nat} (ld : l ≤ d) (one : 1 ≤ R.one ∧ R.one ≤ d) (h : ¬ R.firm l) (pl : 2 * d ≤ n ∨ R.plain l) {k : Nat} (m : Mix k x) :
    (k = n - 1 → Can d R l x (some 1) ∧ Can d R l x none) ∧ (k = 1 → Can d R l x (some 0) ∧ Can d R l x none) := by
  have hn : 0 < n := by have := f.more; omega
  have hd := f.pos; have n3 := f.two
  have sd : slot d n (n - 1) = d := Nat.le_antisymm (slot_le hn (by omega)) ((need_le hn hd).2 (by have := need_top f.more hd; omega))
  have top := need_top f.more hd; have le := need_mono (d := d) (n := n) ld
  have sl := slot_need_eq (d := d) (n := n) (by have := f.more; omega) hd l
  have blank : ∀ v w, v ≠ w → n - 1 ≤ num x (some v) → 1 ≤ k → k < n → Can d R l x none := fun v w ne c k1 k2 => by
    by_cases t : R.two = 0
    · refine can_none_two hn (v := 1) (w := 0) (a := k) (b := n - k) (c := 0) (by omega) (by rw [m.1]; exact Nat.le_refl _) (by rw [m.2]; exact Nat.le_refl _) (Nat.zero_le _) k1 (by omega) (line_none.2 (Or.inl t)) ?_
      rw [Nat.add_zero, show k + (n - k) = n by omega, slot_all hn]; exact ld
    by_cases t2 : l < R.two
    · exact can_blank f m k1 k2 ld t2 pl
    · have : l < R.one := Nat.lt_of_not_le fun c => h ⟨one.1, by omega, c, by omega⟩
      exact can_none_one hn (v := v) (w := w) (a := need d n l) (c := 0) ne (by omega) (Nat.zero_le _) (by omega) (by rw [Nat.add_zero]; omega)
  have full : ∀ v w, v ≠ w → n - 1 ≤ num x (some v) → Can d R l x (some v) := fun v w ne c =>
    can_one hn (w := w) (a := n - 1) (c := 0) ne c (Nat.zero_le _) one.1 (by rw [sd]; exact one.2) (by rw [Nat.add_zero, sd]; exact ld)
  constructor
  · intro e; have c : n - 1 ≤ num x (some 1) := by rw [m.1]; omega
    exact ⟨full 1 0 (by omega) c, blank 1 0 (by omega) c (by omega) (by omega)⟩
  · intro e; have c : n - 1 ≤ num x (some 0) := by rw [m.2]; omega
    exact ⟨full 0 1 (by omega) c, blank 0 1 (by omega) c (by omega) (by omega)⟩
end Wide
