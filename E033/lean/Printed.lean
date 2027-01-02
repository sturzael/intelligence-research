import Examples
/-!
Theorem 12 as we read it in the paper (Definitions 6, 9, 10, 11, Assumption 1, Proviso 1), and an algorithm with which it goes wrong. Lean 4.24.0, no Mathlib.
-/
namespace Wide
variable {d n gap : Nat} {A : Alg}

/-- Normal form and Assumption 1: thresholds of `mult` lines go down; if all rounds before round `i` are non-preserving under the permanent promise, the lines of round `i` ask for at least that promise. -/
structure Alg.assumed (A : Alg) : Prop where
  sorted : ∀ i, i < A.r → (A.rule i).mult.Pairwise fun a b => b.1 < a.1
  one : ∀ i, i < A.r → (∀ m, m < i → (A.rule m).firm (A.always m).lv) → 1 ≤ (A.rule i).one → (A.always i).lv ≤ (A.rule i).one
  two : ∀ i, i < A.r → (∀ m, m < i → (A.rule m).firm (A.always m).lv) → 1 ≤ (A.rule i).two → (A.always i).lv ≤ (A.rule i).two
/-- Definition 11. In shares, part 4 reads: mult/2 ≥ 1 - c and uni ≥ 1 - c, where c is the `uni` share of the deciding round. -/
structure Alg.printedSafe (d : Nat) (A : Alg) : Prop where
  two : 1 ≤ (A.rule 0).two
  one : ∀ i, i < A.r → 1 ≤ (A.rule i).one
  smor : ∀ l, l ∈ (A.rule 0).mult → l.2 = .smor
  mult_share : 2 * d + 3 ≤ (A.rule 0).two + 2 * (A.rule A.ir).one
  uni_share : d + 2 ≤ (A.rule 0).one + (A.rule A.ir).one
/-- Definitions 9 and 10: the promise of the first round reaches the `uni` line or the border max(1 - uni, 1 - mult/2). -/
def Alg.printedUnifier (d : Nat) (A : Alg) (w : Nat → Net) : Prop :=
  ((A.rule 0).two ≤ (w 0).lv ∧ ((A.rule 0).one ≤ (w 0).lv ∨ (d + 2 ≤ (A.rule 0).one + (w 0).lv ∧ 2 * d + 3 ≤ (A.rule 0).two + 2 * (w 0).lv))) ∧
  ∃ e, e < A.ir ∧ (w e).same = true ∧ (∀ i, 1 ≤ i → i ≤ e → (A.rule i).firm (w i).lv) ∧ ∀ i, e < i → i < A.ir → (A.rule i).solo (w i).lv
/-- The condition of Theorem 12. -/
def Alg.printed (d : Nat) (A : Alg) : Prop := A.printedSafe d ∧ ∃ i j, i ≤ j ∧ j < A.k ∧ A.printedUnifier d (A.special i) ∧ A.decider (A.special j)

/-- In a sorted list every line can count. -/
theorem find_sorted : ∀ {L : List (Nat × Op)}, L.Pairwise (fun a b => b.1 < a.1) → ∀ l, l ∈ L → (L.find? fun x => x.1 < l.1 + 1) = some l
  | [], _, l, h => by simp at h
  | x :: L, s, l, h => by
    rw [List.pairwise_cons] at s
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := s.1 l h
      rw [List.find?_cons, show decide (x.1 < l.1 + 1) = false by simp; omega]; exact find_sorted s.2 l h
theorem lowest_mem : ∀ {L : List (Nat × Op)}, ∀ l, l ∈ L → 1 ≤ lowest L ∧ lowest L ≤ l.1 + 1
  | [], l, h => by simp at h
  | x :: L, l, h => by
    simp only [lowest]
    rcases List.mem_cons.1 h with rfl | h
    · split <;> omega
    · have := lowest_mem l h; split <;> omega

/-- **The printed condition is sufficient**, with no extra assumption. -/
theorem good_of_printed (L : Legal d A) (as : A.assumed) : A.printed d → A.good d := by
  have a1 := as.one 0 L.r0 (fun _ h => by omega); have a2 := as.two 0 L.r0 (fun _ h => by omega)
  have uni : 1 ≤ (A.rule 0).one → 1 ≤ (A.rule 0).two → ∀ k, A.fits d k ↔ (d + 2 ≤ (A.rule 0).one + k ∧ 2 * d + 3 ≤ (A.rule 0).two + 2 * k) := fun o t k => by
    rw [Alg.fits, Alg.one0, Alg.two0, Nat.max_eq_left (a1 o), Nat.max_eq_left (a2 t)]
  have rest : 1 ≤ (A.rule 0).one → 1 ≤ (A.rule 0).two → ∀ w, A.unifier d w ↔ A.printedUnifier d w := fun o t w => by
    rw [Alg.unifier, Alg.printedUnifier, Alg.opens, uni o t]
  rintro ⟨s, i, j, ij, jk, u, de⟩
  have o := s.one 0 L.r0; have t := s.two
  refine ⟨⟨t, s.one, fun l _ _ c => ?_, Or.inl ((uni o t _).2 ⟨s.uni_share, s.mult_share⟩)⟩, i, j, ij, jk, (rest o t _).2 u, de⟩
  simp only [Rule.line, Option.map_eq_some_iff] at c; obtain ⟨x, hx, e⟩ := c
  have := s.smor x (List.mem_of_find?_eq_some hx); rw [e] at this; cases this

/-- **If the deciding round asks for at least its permanent promise, Theorem 12 as printed is the right condition.** -/
theorem good_iff_printed (L : Legal d A) (as : A.assumed) (h : (A.always A.ir).lv ≤ (A.rule A.ir).one) : A.good d ↔ A.printed d := by
  have a1 := as.one 0 L.r0 (fun _ h => by omega); have a2 := as.two 0 L.r0 (fun _ h => by omega)
  have uni : 1 ≤ (A.rule 0).one → 1 ≤ (A.rule 0).two → ∀ k, A.fits d k ↔ (d + 2 ≤ (A.rule 0).one + k ∧ 2 * d + 3 ≤ (A.rule 0).two + 2 * k) := fun o t k => by
    rw [Alg.fits, Alg.one0, Alg.two0, Nat.max_eq_left (a1 o), Nat.max_eq_left (a2 t)]
  have rest : 1 ≤ (A.rule 0).one → 1 ≤ (A.rule 0).two → ∀ w, A.unifier d w ↔ A.printedUnifier d w := fun o t w => by
    rw [Alg.unifier, Alg.printedUnifier, Alg.opens, uni o t]
  refine ⟨?_, good_of_printed L as⟩
  · rintro ⟨s, i, j, ij, jk, u, de⟩
    have o := s.one 0 L.r0; have t := s.two
    have f := (uni o t _).1 (s.share.elim id fun ⟨_, f⟩ => ⟨by have := f.1; omega, by have := f.2; omega⟩)
    refine ⟨⟨t, s.one, fun l hl => ?_, f.2, f.1⟩, i, j, ij, jk, (rest o t _).1 u, de⟩
    have m := lowest_mem l hl
    have := s.smor (l.1 + 1) (L.mult_lt 0 L.r0 l hl) (Nat.le_trans (a2 t) m.2)
    rw [Rule.line, find_sorted (as.sorted 0 L.r0) l hl] at this
    cases e : l.2 with | smor => rfl | min => exact absurd (by simp [e]) this

/-- Round 1: "only one value, from more than 5/6: take it; several, from more than 4/6: take the most frequent". That is the new input. Round 2: "only one value, from more than 3/6: decide it".
Everybody always hears more than 4/6 of all. Once in a while everybody hears the same machines, more than 5/6 of all. -/
def overlooked : Alg where
  r := 2
  ir := 1
  rule i := if i = 0 then ⟨some 5, [(4, .smor)]⟩ else ⟨some 3, []⟩
  always _ := ⟨some 4, false⟩
  k := 1
  special _ i := if i = 0 then ⟨some 5, true⟩ else ⟨some 4, false⟩
theorem below_two {P : Nat → Prop} (a : P 0) (b : P 1) : ∀ i, i < 2 → P i := fun i hi => by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption
theorem overlooked_legal : Legal 6 overlooked where
  ir_pos := by decide
  ir_lt := by decide
  uni_lt := below_two (fun k h => by cases h; omega) (fun k h => by cases h; omega)
  mult_lt := below_two (fun l h => by simp [overlooked] at h; subst h; decide) (fun l h => by simp [overlooked] at h)
  always_lt := fun i _ k h => by cases h; omega
  special_lt := fun j _ => below_two (fun k h => by cases h; omega) (fun k h => by cases h; omega)
  implies := fun j _ => below_two (fun k h => by cases h; exact ⟨5, rfl, by omega⟩) (fun k h => by cases h; exact ⟨4, rfl, by omega⟩)
  always_free := fun i _ => rfl
  no_mult := rfl
theorem overlooked_assumed : overlooked.assumed where
  sorted := below_two (by simp [overlooked]) (by simp [overlooked])
  one := below_two (fun _ _ => by decide) (fun h _ => absurd (h 0 (by omega)).2.2.1 (by decide))
  two := below_two (fun _ _ => by decide) (fun _ h => absurd h (by decide))
theorem overlooked_good : overlooked.good 6 := by
  refine ⟨⟨by decide, below_two (by decide) (by decide), fun l _ _ => line_smor, Or.inr ⟨⟨⟨by decide, Or.inr ⟨by decide, by decide⟩⟩, fun i a b => ?_⟩, by decide, by decide⟩⟩,
    0, 0, Nat.le_refl _, by decide, ⟨⟨by decide, Or.inl (by decide)⟩, 0, by decide, rfl, fun i a b => by omega, fun i a b => ?_⟩, below_two ⟨by decide, by decide⟩ ⟨by decide, by decide⟩⟩
  · exact absurd (show i < 1 from b) (by omega)
  · exact absurd (show i < 1 from b) (by omega)
/-- **The printed condition is not necessary.** This algorithm obeys the paper's rules and solves consensus with every number of machines, but it is not syntactically safe in the sense of Definition 11. -/
theorem printed_not_necessary : Legal 6 overlooked ∧ overlooked.assumed ∧ (∀ gap n, 1 ≤ n → Solves gap 6 n overlooked) ∧ ¬ overlooked.printed 6 :=
  ⟨overlooked_legal, overlooked_assumed, fun gap _ hn => solves_of_good overlooked_legal overlooked_good gap hn, fun ⟨s, _⟩ => absurd s.mult_share (by decide)⟩
end Wide
