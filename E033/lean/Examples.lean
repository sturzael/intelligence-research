import Cutoff
/-!
`d + 1` machines are not enough, and neither is any number below `2d + 1`. Lean 4.24.0, no Mathlib.
-/
set_option linter.unusedSimpArgs false
namespace Wide
variable {d n gap : Nat}

def free : Net := ⟨none, false⟩
/-- In every level, a list with `smor` lines only gives `smor`. -/
theorem line_smor {u : Option Nat} {k l : Nat} : Rule.line ⟨u, [(k, .smor)]⟩ l ≠ some .min := by
  simp only [Rule.line, List.find?_cons, List.find?_nil]; split <;> simp

/-! ### Works with fewer than 2d machines, fails from 2d on -/
/-- Round 1: "only one value, from more than 1/d: take it; several, from more than 2/d: take the most frequent". Round 2: "only one value: take it; several, from more than 1/d: take the most frequent".
That is the new input. Round 3: "only one value, from more than (d-1)/d: decide it".
Once in a while there is a good phase: everybody hears more than 2/d of all, then everybody hears the same machines, at least one, then everybody hears more than (d-1)/d of all. -/
def late (d : Nat) : Alg where
  r := 3
  ir := 2
  rule i := if i = 0 then ⟨some 1, [(2, .smor)]⟩ else if i = 1 then ⟨some 0, [(1, .smor)]⟩ else ⟨some (d - 1), []⟩
  always _ := free
  k := 1
  special _ i := if i = 0 then ⟨some 2, false⟩ else if i = 1 then ⟨some 0, true⟩ else ⟨some (d - 1), false⟩

theorem late_legal (hd : 3 ≤ d) : Legal d (late d) where
  ir_pos := by simp [late, Rule.one, Rule.two, lowest, Net.lv, lev]
  ir_lt := by show 2 < 3; omega
  uni_lt := fun i hi k h => by simp only [late] at h; (repeat' split at h) <;> simp at h <;> omega
  mult_lt := fun i hi l h => by simp only [late] at h; (repeat' split at h) <;> simp at h <;> (try subst h) <;> simp <;> omega
  always_lt := fun i hi k h => by simp [late, free] at h
  special_lt := fun j hj i hi k h => by simp only [late] at h; (repeat' split at h) <;> simp at h <;> omega
  implies := fun j hj i hi k h => by simp [late, free] at h
  always_free := fun i hi => rfl
  no_mult := rfl
theorem late_works (hd : 3 ≤ d) (hn : 1 ≤ n) (h : n < 2 * d) : Solves gap d n (late d) := by
  refine solves_of_goodAt hn (late_legal hd) ⟨by simp [late, Rule.one, Rule.two, lowest, Net.lv, lev], fun i hi => ?_, fun l _ _ => line_smor, Or.inl (Alg.fits.at hn ?_), 0, 0, Nat.le_refl _, Nat.zero_lt_one, ⟨⟨by simp [late, Rule.one, Rule.two, lowest, Net.lv, lev], Or.inl (by simp [late, Rule.one, Rule.two, lowest, Net.lv, lev])⟩, 1, by simp [late, Rule.one, Rule.two, lowest, Net.lv, lev], rfl, fun i a b => ?_, fun i a b => ?_⟩, fun i hi => ?_⟩ gap
  · simp only [late]; (repeat' split) <;> simp [Rule.one, lev]
  · simp [Alg.fits, Alg.one0, Alg.two0, late, free, Rule.one, Rule.two, Net.lv, lev, lowest]; omega
  · have : i = 1 := by omega
    subst this
    refine ⟨by simp [late, Rule.one, Rule.two, lowest, Net.lv, lev], by simp [late, Rule.one, Rule.two, lowest, Net.lv, lev], by simp [late, Rule.one, Rule.two, lowest, Net.lv, lev], fun s s2 _ => ?_⟩
    show 2 ≤ slot d n s
    refine (lt_slot hn).2 ?_
    have := Nat.mul_le_mul_left d s2; omega
  · exact absurd (show i < 2 from b) (by omega)
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by have : i < 3 := hi; omega
    rcases this with rfl | rfl | rfl <;> simp [late, Rule.solo, Rule.one, Net.lv, lev]
theorem late_bad : ¬ (late d).good d := by
  rintro ⟨_, i, j, _, jk, ⟨_, e, e1, e2, e3, _⟩, _⟩
  have e1 : e < 2 := e1
  have : e = 1 := by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | h
    · simp [late] at e2
    · exact h
  subst this
  have := (e3 1 (Nat.le_refl _) (Nat.le_refl _)).2.2.2
  simp [late, Rule.two, lowest, Net.lv, lev] at this
/-- **For every `d ≥ 3` this algorithm solves consensus with fewer than `2d` machines and with no larger number.** So `d + 1`, and even `2d - 1`, machines are not enough to check. -/
theorem late_exactly (hd : 3 ≤ d) (hg : gap ≤ 1) (hn : 1 ≤ n) : Solves gap d n (late d) ↔ n < 2 * d := by
  refine ⟨fun s => Nat.lt_of_not_le fun h => late_bad (d := d) ?_, late_works hd hn⟩
  exact good_of_solves (fit_large (by omega) (by omega) (Or.inr ⟨h, by simp [Alg.two0, late, free, Rule.two, lowest, Net.lv, lev]⟩)) (late_legal hd) hg (Or.inl h) s

/-! ### Works with 2d machines, fails from 2d + 1 on -/
/-- Round 1: "only one value, from more than (d-1)/d: take it; several, from more than 1/d: take the most frequent". That is the new input. Round 2: "only one value, from more than (d-1)/d: decide it".
Once in a while everybody hears the same machines, more than (d-1)/d of all, and then again more than (d-1)/d. -/
def odd (d : Nat) : Alg where
  r := 2
  ir := 1
  rule i := if i = 0 then ⟨some (d - 1), [(1, .smor)]⟩ else ⟨some (d - 1), []⟩
  always _ := free
  k := 1
  special _ i := ⟨some (d - 1), i == 0⟩
theorem odd_legal (hd : 2 ≤ d) : Legal d (odd d) where
  ir_pos := Nat.le_refl 1
  ir_lt := by show 1 < 2; omega
  uni_lt := fun i hi k h => by simp only [odd] at h; split at h <;> simp at h <;> omega
  mult_lt := fun i hi l h => by simp only [odd] at h; split at h <;> simp at h <;> (try subst h) <;> simp <;> omega
  always_lt := fun i hi k h => by simp [odd, free] at h
  special_lt := fun j hj i hi k h => by simp only [odd] at h; simp at h; omega
  implies := fun j hj i hi k h => by simp [odd, free] at h
  always_free := fun i hi => rfl
  no_mult := rfl
/-- It works with `2d` machines and with `d` or fewer. -/
theorem odd_works (hd : 2 ≤ d) (hn : 1 ≤ n) (h : n = 2 * d ∨ n ≤ d) : Solves gap d n (odd d) := by
  have e : d - 1 + 1 = d := by omega
  have top : ∀ b, d ≤ slot d n b → (n = 2 * d ∧ 2 * d ≤ b + 1) ∨ n ≤ b := fun b hb => by
    have := (lt_slot (d := d) hn (k := d - 1) (c := b)).1 (by omega)
    rw [Nat.sub_mul] at this
    rcases h with h | h
    · subst h
      have : d * (2 * d - 2) < d * b := by rw [Nat.mul_sub]; omega
      have := Nat.lt_of_mul_lt_mul_left this; omega
    · exact Or.inr (Nat.le_of_not_lt fun c => by
        have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt c); rw [Nat.mul_succ] at this; omega)
  have fit : (odd d).fitsAt d n d := by
    constructor <;> intro a b ha hb
    · have ha : d ≤ slot d n a := Nat.le_trans (by simp [Alg.one0, odd, free, Rule.one, Net.lv, lev, e]) ha
      have := top a ha; have := top b hb; omega
    · have ha : 2 ≤ slot d n a := Nat.le_trans (by simp [Alg.two0, odd, free, Rule.two, lowest, Net.lv, lev]) ha
      have t := top b hb
      have a1 := (lt_slot (d := d) hn (k := 1) (c := a)).1 ha
      have a0 : 0 < a := Nat.pos_of_ne_zero fun z => by subst z; omega
      rcases t with ⟨z, t⟩ | t
      · have : d * 2 < d * a := by omega
        have := Nat.lt_of_mul_lt_mul_left this; omega
      · omega
  refine solves_of_goodAt hn (odd_legal hd) ⟨Nat.succ_le_succ (Nat.zero_le _), fun i hi => ?_, fun l _ _ => line_smor, Or.inl ?_, 0, 0, Nat.le_refl _, Nat.zero_lt_one, ⟨⟨?_, Or.inl ?_⟩, 0, Nat.zero_lt_one, rfl, fun i a b => by omega, fun i a b => ?_⟩, fun i hi => ?_⟩ gap
  · simp only [odd]; split <;> simp [Rule.one, lev]
  · have : ((odd d).rule (odd d).ir).one = d := by simp [odd, Rule.one, lev, e]
    rw [this]; exact fit
  · simp [odd, Rule.two, lowest, Net.lv, lev]; omega
  · simp [odd, Rule.one, Net.lv, lev]
  · exact absurd (show i < 1 from b) (by omega)
  · simp only [odd, Rule.solo]; split <;> simp [Rule.one, Net.lv, lev]
theorem odd_bad (hd : 1 ≤ d) : ¬ (odd d).good d := by
  rintro ⟨s, _⟩
  have e : d - 1 + 1 = d := by omega
  rcases s.share with h | ⟨_, h⟩ <;> simp [Alg.fits, Alg.one0, Alg.two0, odd, free, Rule.one, Rule.two, lowest, Net.lv, lev, e] at h <;> omega
theorem odd_plain (hd : 2 ≤ d) : (odd d).plain := fun i hi => by
  have : i = 0 := by have : i < 1 := hi; omega
  subst this; simp [Rule.plain, odd, free, Rule.one, Net.lv, lev]; omega
/-- **It fails with `d + 1` machines and with every number from `2d + 1` on, but `2d` machines don't show it.** -/
theorem odd_fails (hd : 2 ≤ d) (hg : gap ≤ 1) (h : n = d + 1 ∨ 2 * d + 1 ≤ n) : ¬ Solves gap d n (odd d) := by
  intro s; rcases h with rfl | h
  · exact odd_bad (by omega) (good_of_solves (fit_small hd ((odd_legal hd).two0_le (odd_legal hd).r0)) (odd_legal hd) hg (Or.inr (odd_plain hd)) s)
  · exact odd_bad (by omega) ((solves_iff_good (by omega) (odd_legal hd) hg h).1 s)

/-- **Exactly `2d + 1`.** For `d ≥ 3`, a check with one number `N` of machines settles all larger numbers for every algorithm in the language exactly if `N ≥ 2d + 1`. -/
theorem check_exactly (hd : 3 ≤ d) (hg : gap ≤ 1) {N : Nat} (hN : 1 ≤ N) :
    (∀ A, Legal d A → Solves gap d N A → ∀ n, N ≤ n → Solves gap d n A) ↔ 2 * d + 1 ≤ N := by
  constructor
  · refine fun h => Nat.lt_of_not_le fun c => ?_
    by_cases e : N = 2 * d
    · exact odd_fails (n := N + 1) (by omega) hg (Or.inr (by omega)) (h _ (odd_legal (by omega)) (odd_works (by omega) hN (Or.inl e)) _ (Nat.le_succ N))
    · have := (late_exactly hd hg (n := 2 * d) (by omega)).1 (h _ (late_legal hd) (late_works hd hN (by omega)) _ (by omega)); omega
  · exact fun h A L s n hn => cutoff (by omega) L hg h s n (by omega)

/-- **Exactly `d + 1` if every "only one value" line before the new input asks for more than some positive share.** `d + 1` machines are then enough, and `d` are not. -/
theorem cutoff_positive (hd : 2 ≤ d) {A : Alg} (L : Legal d A) (po : ∀ i, i < A.ir → (A.rule i).uni ≠ some 0) (hg : gap ≤ 1) (s : Solves gap d (d + 1) A) : ∀ n, 1 ≤ n → Solves gap d n A := by
  have h : ∀ i, i < A.ir → (A.rule i).one ≠ 1 := fun i hi c => po i hi (by
    cases e : (A.rule i).uni with
    | none => rw [Rule.one, e] at c; cases c
    | some k => rw [Rule.one, e] at c; rw [show k = 0 from Nat.succ.inj c])
  exact cutoff_plain hd L (fun i hi => ⟨fun c => h i hi c.2.1, fun j _ c => h i hi c.2.1⟩) hg s
theorem d_not_enough (hd : 2 ≤ d) (hg : gap ≤ 1) : Legal d (odd d) ∧ (∀ i, i < (odd d).ir → ((odd d).rule i).uni ≠ some 0) ∧ (∀ n, 1 ≤ n → n ≤ d → Solves gap d n (odd d)) ∧ ¬ Solves gap d (d + 1) (odd d) :=
  ⟨odd_legal hd, fun i _ => by simp only [odd]; split <;> simp <;> omega, fun _ hn h => odd_works hd hn (Or.inr h), odd_fails hd hg (Or.inl rfl)⟩

/-- With shares that are multiples of 1/2 nothing solves consensus for all numbers of machines: nothing is good. -/
theorem no_halves {A : Alg} (L : Legal 2 A) : ¬ A.good 2 := by
  rintro ⟨s, _⟩
  have a := L.two0_le L.r0; have b := L.one_le L.ir_lt; have c := L.lv_le L.ir_lt
  rcases s.share with h | ⟨_, h⟩ <;> have := h.2 <;> omega
end Wide
