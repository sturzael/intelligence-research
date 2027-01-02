import Disagree
/-! If no unifier comes before or with a decider, everybody can wait for ever. Lean 4.24.0, no Mathlib. -/
set_option linter.unusedSectionVars false
namespace Wide
variable {d n : Nat} {A : Alg}

/-- A phase in which nobody decides. -/
def Quiet (d : Nat) {n : Nat} (A : Alg) (w : Nat → Net) (i i' : Fin n → Nat) : Prop := Phase d A w i i' fun _ => none

section
variable (hn : 0 < n) (L : Legal d A)
include hn L

/-- If all can be made to write nothing before the new input, the inputs stay and nobody decides. -/
theorem quiet_early {w : Nat → Net} (lw : ∀ m, m < A.r → (w m).lv ≤ d) {i : Fin n → Nat} {j : Nat} {x : Fin n → Vote} (jr : j < A.ir) (re : Reach d A w 0 (fun p => some (i p)) j x)
    (c : Can d (A.rule j) (w j).lv x none) : Quiet d A w i i := by
  have ir := L.ir_lt
  exact ⟨_, re.trans ((Reach.one (goes_const hn c)).trans (reach_none hn jr fun m h => lw m (by omega))), reach_none hn (Nat.le_of_lt ir) lw, rfl⟩
/-- If all have `v` and can be made to write nothing later, they keep it and nobody decides. -/
theorem quiet_solo {w : Nat → Net} (lw : ∀ m, m < A.r → (w m).lv ≤ d) (v : Nat) {j : Nat} (jr : j < A.r) (one : ∀ m, m < j → 1 ≤ (A.rule m).one)
    (c : Can d (n := n) (A.rule j) (w j).lv (fun _ => some v) none) {i : Fin n → Nat} {s : Nat} (sj : s ≤ j) (sr : s ≤ A.ir) (re : Reach d A w 0 (fun p => some (i p)) s fun _ => some v) :
    Quiet d A w i i ∨ Quiet d A w i fun _ => v := by
  have ir := L.ir_lt
  rcases Nat.lt_or_ge j A.ir with h | h
  · exact Or.inl (quiet_early hn L lw h (re.trans (reach_all hn v sj (fun m h => lw m (by omega)) fun m _ h => ⟨one m h, L.one_le (by omega)⟩)) c)
  · exact Or.inr ⟨_, re.trans (reach_all hn v sr (fun m h => lw m (by omega)) fun m _ h => ⟨one m (by omega), L.one_le (by omega)⟩),
      (reach_all hn v h (fun m h => lw m (by omega)) fun m _ h => ⟨one m h, L.one_le (by omega)⟩).trans ((Reach.one (goes_const hn c)).trans (reach_none hn jr lw)), rfl⟩
theorem solo_blank {R : Rule} {l v : Nat} (dn : d ≤ n) (hd : 0 < d) (ld : l ≤ d) (h : ¬ R.solo l) : Can d (n := n) R l (fun _ => some v) none := by
  have le : need d n l ≤ n := (need_le hn hd).1 (by rw [slot_n hn]; exact ld)
  by_cases o : R.one = 0
  · exact can_none_one hn (v := v) (w := v + 1) (a := n) (c := 0) (by omega) (by rw [num_const]; exact Nat.le_refl _) (Nat.zero_le _) (by omega) (by rw [Nat.add_zero, slot_n hn]; exact ld)
  · refine can_none_one hn (v := v) (w := v + 1) (a := need d n l) (c := 0) (by omega) (by rw [num_const]; exact le) (Nat.zero_le _) ?_ (slot_need hn hd _)
    rw [slot_need_eq dn hd]; exact fun c => h ⟨c.1, c.2⟩
end

/-- Nearly all machines, or all, have input 1. -/
def Heavy (i : Fin n → Nat) : Prop := i = inp n (n - 1) ∨ i = fun _ => 1

section
variable (f : Fit d n A.two0) (L : Legal d A) (one : ∀ i, i < A.r → 1 ≤ (A.rule i).one)
include f L one

/-- **Without a decider, nobody decides even if nearly all agree.** -/
theorem heavy_quiet {w : Nat → Net} (lw : ∀ m, m < A.r → (w m).lv ≤ d) (nd : ¬ A.decider w) {i : Fin n → Nat} (h : Heavy i) : ∃ i', Heavy i' ∧ Quiet d A w i i' := by
  have hd := f.pos; have hn : 0 < n := by have := f.more; omega
  have dn : d ≤ n := by have := f.more; omega
  simp only [Alg.decider, Classical.not_forall] at nd; obtain ⟨j, jr, ns⟩ := nd
  have bl : Can d (n := n) (A.rule j) (w j).lv (fun _ => some 1) none := solo_blank hn L dn hd (lw j jr) ns
  rcases h with rfl | rfl
  · have m := mix_inp (n := n) (k := n - 1) (by omega)
    have top := need_top f.more hd; have le := need_mono (d := d) (n := n) (lw 0 L.r0)
    have sd : slot d n (n - 1) = d := Nat.le_antisymm (slot_le hn (by omega)) ((need_le hn hd).2 (by omega))
    by_cases j0 : j = 0
    · subst j0
      refine ⟨_, Or.inl rfl, quiet_early hn L lw L.ir0 .refl (can_none_one hn (v := 1) (w := 0) (a := need d n (w 0).lv) (c := 0) (by omega) (by rw [m.1]; omega) (Nat.zero_le _) ?_ (slot_need hn hd _))⟩
      rw [slot_need_eq dn hd]; exact fun c => ns ⟨c.1, c.2⟩
    · have g : Goes d (A.rule 0) (w 0) (fun p => some (inp n (n - 1) p)) fun _ => some 1 := goes_const hn (can_one hn (v := 1) (w := 0) (a := n - 1) (c := 0) (by omega)
        (by rw [m.1]; exact Nat.le_refl _) (Nat.zero_le _) (one 0 L.r0) (by rw [sd]; exact L.one_le L.r0) (by rw [Nat.add_zero, sd]; exact lw 0 L.r0))
      rcases quiet_solo hn L lw 1 jr (fun m h => one m (by omega)) bl (s := 1) (by omega) L.ir0 (.one g) with q | q
      · exact ⟨_, Or.inl rfl, q⟩
      · exact ⟨_, Or.inr rfl, q⟩
  · refine ⟨_, Or.inr rfl, ?_⟩
    rcases quiet_solo hn L lw 1 jr (fun m h => one m (by omega)) bl (s := 0) (Nat.zero_le _) (Nat.zero_le _) .refl with q | q <;> exact q

variable (two : 1 ≤ (A.rule 0).two)
include two

/-- Enough machines agree on their share to change up to half of the inputs. -/
theorem half_need {c : Nat} (h : d + 2 ≤ 2 * c) : n ≤ 2 * need d n c := by
  have hd := f.pos; have hn : 0 < n := by have := f.more; omega
  have s := (lt_slot (d := d) hn (k := c - 1) (c := need d n c)).1 (by have := slot_need hn hd (d := d) (n := n) c; omega)
  have a : d * n ≤ 2 * (c - 1) * n := Nat.mul_le_mul_right n (by omega)
  rw [Nat.mul_assoc] at a
  exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (a := d) (by rw [Nat.mul_left_comm]; omega))

theorem count_between {a b : Nat} (h : a ≤ b) (bn : b ≤ n) : count (fun p : Fin n => decide (a ≤ p.val ∧ p.val < b)) = b - a := by
  have s := count_split (fun p : Fin n => decide (p.val < b)) fun p => decide (p.val < a)
  rw [count_first bn, show count (fun p : Fin n => decide (p.val < b) && decide (p.val < a)) = a from (count_congr fun p => by
    by_cases c : p.val < a <;> simp [c]; omega).trans (count_first (by omega))] at s
  have : count (fun p : Fin n => decide (p.val < b) && !decide (p.val < a)) = count (fun p : Fin n => decide (a ≤ p.val ∧ p.val < b)) := count_congr fun p => by
    by_cases c : p.val < a <;> by_cases c' : p.val < b <;> simp [c, c'] <;> omega
  omega

/-- **Under the permanent promise alone, the number of ones can be moved about** while nobody decides. -/
theorem move (sh : A.fits d (A.rule A.ir).one ∨ A.steady d) {a b : Nat} (a1 : n ≤ 2 * a) (a2 : a < n) (b1 : n ≤ 2 * b) (b2 : b < n)
    (c0 : Can d (A.rule 0) (A.always 0).lv (fun p => some (inp n a p)) (some 0)) (c1 : Can d (A.rule 0) (A.always 0).lv (fun p => some (inp n a p)) (some 1)) :
    Quiet d A A.always (inp n a) (inp n b) := by
  have hd := f.pos; have hn : 0 < n := by have := f.more; omega
  have n3 := f.two; have ir := L.ir_lt
  have lw : ∀ m, m < A.r → (A.always m).lv ≤ d := fun m h => L.lv_le h
  by_cases tw : ∀ m, 1 ≤ m → m < A.ir → 1 ≤ (A.rule m).two
  · have m := mix_pat (n := n) (k := b) (by omega)
    have re := reach_mix (A := A) (w := A.always) f L.ir0 (fun m h => lw m (by omega)) (fun m _ h => L.always_free m (by omega))
      (fun m a h => ⟨⟨one m (by omega), L.one_le (by omega)⟩, tw m a h, L.two_le (by omega)⟩) c0 c1 (pat n b (some 1) (some 0)) fun p => by by_cases c : p.val < b <;> simp [pat, c]
    refine ⟨_, re, (Reach.one (goes_const hn (can_none_two hn (v := 1) (w := 0) (a := b) (b := n - b) (c := 0) (by omega) (by rw [m.1]; exact Nat.le_refl _) (by rw [m.2]; exact Nat.le_refl _) (Nat.zero_le _) (by omega) (by omega)
      (line_none.2 (Or.inl L.two_ir)) ?_))).trans (reach_none hn ir lw), ?_⟩
    · rw [Nat.add_zero, show b + (n - b) = n by omega, slot_n hn]; exact lw _ ir
    · funext p; by_cases c : p.val < b <;> simp [inp, pat, c]
  · simp only [Classical.not_forall] at tw; obtain ⟨m, m1, m2, m3⟩ := tw
    have fo : A.fits d (A.rule A.ir).one := sh.resolve_right fun s => m3 (s.2 m m1 m2).2.1
    have td : A.two0 ≤ d := Nat.max_le.2 ⟨L.two_le L.r0, L.lv_le L.r0⟩
    have big := half_need f L one two (c := (A.rule A.ir).one) (by have := fo.2; omega)
    obtain ⟨j, ⟨j1, j2, j3⟩, mn⟩ := least_num (P := fun m => 1 ≤ m ∧ m < A.ir ∧ ¬ 1 ≤ (A.rule m).two) ⟨m, m1, m2, m3⟩
    have to : ∀ y : Fin n → Vote, (∀ p, y p = some 1 ∨ y p = some 0) → Reach d A A.always 0 (fun p => some (inp n a p)) j y :=
      reach_mix f j1 (fun m h => lw m (by omega)) (fun m _ h => L.always_free m (by omega))
        (fun m a h => ⟨⟨one m (by omega), L.one_le (by omega)⟩, Classical.byContradiction fun c => (by have := mn m ⟨a, by omega, c⟩; omega), L.two_le (by omega)⟩) c0 c1
    have so : ∀ {k : Nat}, k ≤ n → _ := fun {k} kn => soft f (lw j (by omega)) ⟨one j (by omega), L.one_le (by omega)⟩ (fun c => j3 c.2.1) (Or.inr fun c => by omega) (mix_pat (n := n) (k := k) kn)
    have part : ∀ {v lo hi : Nat}, lo ≤ hi → hi ≤ n → 2 * (hi - lo) ≤ n → (∀ y : Fin n → Vote, (∀ p, y p = some v ∨ y p = none) → Reach d A A.always 0 (fun p => some (inp n a p)) A.ir y) →
        Quiet d A A.always (inp n a) fun p => if lo ≤ p.val ∧ p.val < hi then v else inp n a p := fun {v lo hi} h1 h2 h3 re => by
      let y : Fin n → Vote := fun p => if lo ≤ p.val ∧ p.val < hi then some v else none
      have n1 : num y (some v) = hi - lo := by
        rw [← count_between f L one two h1 h2]; refine count_congr fun p => ?_
        by_cases c : lo ≤ p.val ∧ p.val < hi <;> simp [y, c]
      have n2 : num y (some v) + num y none = n := by
        rw [show num y none = count fun p => !(y p == some v) from count_congr fun p => by by_cases c : lo ≤ p.val ∧ p.val < hi <;> simp [y, c]]
        exact count_not _
      have top := need_top f.more hd; have l1 := need_mono (d := d) (n := n) (lw _ ir); have l2 := need_pos (d := d) (n := n) (one _ ir)
      refine ⟨y, re y fun p => ?_, (Reach.one (goes_const hn ?_)).trans (reach_none hn ir lw), ?_⟩
      · by_cases c : lo ≤ p.val ∧ p.val < hi <;> simp [y, c]
      · exact can_none_one hn (v := v) (w := v + 1) (a := min (hi - lo) (need d n (A.rule A.ir).one - 1)) (c := n - (hi - lo)) (by omega) (by omega) (by omega)
          (fun c => by have := (need_le hn hd).1 c.2; omega) ((need_le hn hd).2 (by omega))
      · funext p; by_cases c : lo ≤ p.val ∧ p.val < hi <;> simp [y, c]
    rcases Nat.le_total a b with ab | ab
    · have s := (so (k := n - 1) (by omega)).1 rfl
      have q := part (v := 1) ab (by omega) (by omega) fun y hy => (to _ fun p => by by_cases c : p.val < n - 1 <;> simp [pat, c]).trans
        (reach_some_none f.more hd 1 j2 (fun m h => lw m (by omega)) (fun m _ h => L.always_free m (by omega)) (fun m _ h => ⟨one m (by omega), L.one_le (by omega)⟩) s.1 s.2 y hy)
      have e : (fun p : Fin n => if a ≤ p.val ∧ p.val < b then 1 else inp n a p) = inp n b := funext fun p => by
        by_cases c : p.val < a <;> by_cases c' : p.val < b <;> simp [inp, c, c'] <;> omega
      rwa [e] at q
    · have s := (so (k := 1) (by omega)).2 rfl
      have q := part (v := 0) ab (by omega) (by omega) fun y hy => (to _ fun p => by by_cases c : p.val < 1 <;> simp [pat, c]).trans
        (reach_some_none f.more hd 0 j2 (fun m h => lw m (by omega)) (fun m _ h => L.always_free m (by omega)) (fun m _ h => ⟨one m (by omega), L.one_le (by omega)⟩) s.1 s.2 y hy)
      have e : (fun p : Fin n => if b ≤ p.val ∧ p.val < a then 0 else inp n a p) = inp n b := funext fun p => by
        by_cases c : p.val < a <;> by_cases c' : p.val < b <;> simp [inp, c, c'] <;> omega
      rwa [e] at q

variable (sm : ∀ l, l ≤ d → (A.always 0).lv ≤ l → (A.rule 0).line l ≠ some .min)
include sm

/-- Half zeros, half ones: both can be given under any promise. -/
theorem half_can {l : Nat} (h1 : (A.always 0).lv ≤ l) (h2 : l ≤ d) : Can d (A.rule 0) l (fun p => some (inp n ((n + 1) / 2) p)) (some 0) ∧ Can d (A.rule 0) l (fun p => some (inp n ((n + 1) / 2) p)) (some 1) := by
  have hn : 0 < n := by have := f.more; omega
  obtain ⟨k, k1, k2, k3, k4, hk⟩ := both (R := A.rule 0) f h2 ⟨one 0 L.r0, L.one_le L.r0⟩ ⟨two, L.two_le L.r0⟩
  rcases k4 with ⟨_, s, _, sn, sl, e⟩ | ⟨k4, _⟩
  · exact absurd e (sm _ (slot_le hn sn) (Nat.le_trans h1 sl))
  · have : k = (n + 1) / 2 := by omega
    subst this; exact hk _ (mix_inp (by omega))

/-- **Without a unifier, disagreement can last.** -/
theorem stay (pl : ∀ i, i < A.ir → 2 * d ≤ n ∨ ∀ j, j < A.k → (A.rule i).plain (A.special j i).lv) {q : Nat} (hq : q < A.k) (nu : ¬ A.unifier d (A.special q)) :
    ∃ b, n ≤ 2 * b ∧ b < n ∧ Can d (A.rule 0) (A.always 0).lv (fun p => some (inp n b p)) (some 0) ∧ Can d (A.rule 0) (A.always 0).lv (fun p => some (inp n b p)) (some 1) ∧
      Quiet d A (A.special q) (inp n b) (inp n b) := by
  have hd := f.pos; have hn : 0 < n := by have := f.more; omega
  have n3 := f.two; have ir := L.ir_lt; have dn : d ≤ n := by have := f.more; omega
  have lw : ∀ m, m < A.r → (A.special q m).lv ≤ d := fun m h => L.sp_le hq h
  have pl' : ∀ i, i < A.ir → 2 * d ≤ n ∨ (A.rule i).plain (A.special q i).lv := fun i hi => (pl i hi).imp id fun h => h q hq
  have up := L.lv_mono hq L.r0; have l0 := lw 0 L.r0
  have base := half_can f L one two sm (Nat.le_refl _) (L.lv_le L.r0)
  have here := half_can f L one two sm up l0
  have m := mix_inp (n := n) (k := (n + 1) / 2) (by omega)
  have top := need_top f.more hd
  have done : Quiet d A (A.special q) (inp n ((n + 1) / 2)) (inp n ((n + 1) / 2)) → ∃ b, n ≤ 2 * b ∧ b < n ∧ Can d (A.rule 0) (A.always 0).lv (fun p => some (inp n b p)) (some 0) ∧
      Can d (A.rule 0) (A.always 0).lv (fun p => some (inp n b p)) (some 1) ∧ Quiet d A (A.special q) (inp n b) (inp n b) := fun h => ⟨(n + 1) / 2, by omega, by omega, base.1, base.2, h⟩
  by_cases t : (A.rule 0).two ≤ (A.special q 0).lv
  · by_cases o : (A.rule 0).one ≤ (A.special q 0).lv ∨ A.fits d (A.special q 0).lv
    · have ne : ∀ e, e < A.ir → (A.special q e).same = true → (∀ i, 1 ≤ i → i ≤ e → (A.rule i).firm (A.special q i).lv) → ∃ i, e < i ∧ i < A.ir ∧ ¬ (A.rule i).solo (A.special q i).lv := fun e h1 h2 h3 =>
        Classical.byContradiction fun c => nu ⟨⟨t, o⟩, e, h1, h2, h3, fun i a b => Classical.byContradiction fun c' => c ⟨i, a, b, c'⟩⟩
      refine done ?_
      have mixto : ∀ {j : Nat}, 0 < j → j ≤ A.ir → (∀ m, m < j → (A.special q m).same = false) → (∀ m, 1 ≤ m → m < j → (A.rule m).firm (A.special q m).lv) → ∀ y : Fin n → Vote, (∀ p, y p = some 1 ∨ y p = some 0) →
          Reach d A (A.special q) 0 (fun p => some (inp n ((n + 1) / 2) p)) j y := fun {j} j0 jr fr fi =>
        reach_mix f j0 (fun m h => lw m (by omega)) (fun m _ h => fr m h) (fun m a h => ⟨⟨one m (by omega), L.one_le (by omega)⟩, (fi m a h).2.1, L.two_le (by omega)⟩) here.1 here.2
      by_cases ex : ∃ j, 1 ≤ j ∧ j < A.ir ∧ ¬ (A.rule j).firm (A.special q j).lv ∧ (∀ m, 1 ≤ m → m < j → (A.rule m).firm (A.special q m).lv) ∧ ∀ m, m < j → (A.special q m).same = false
      · obtain ⟨j, j1, j2, j3, j4, j5⟩ := ex
        exact quiet_early hn L lw j2 (mixto j1 (by omega) j5 j4 (pat n (n - 1) (some 1) (some 0)) fun p => by by_cases c : p.val < n - 1 <;> simp [pat, c])
          ((soft f (lw j (by omega)) ⟨one j (by omega), L.one_le (by omega)⟩ j3 (pl' j j2) (mix_pat (by omega))).1 rfl).2
      · by_cases es : ∃ e, e < A.ir ∧ (A.special q e).same = true
        · obtain ⟨e, ⟨e1, e2⟩, emin⟩ := least_num es
          have efree : ∀ m, m < e → (A.special q m).same = false := fun m h => by
            cases c : (A.special q m).same with | false => rfl | true => have := emin m ⟨by omega, c⟩; omega
          have efirm : ∀ i, 1 ≤ i → i ≤ e → (A.rule i).firm (A.special q i).lv := fun i a b => Classical.byContradiction fun c => by
            obtain ⟨j, ⟨j1, j2, j3⟩, mn⟩ := least_num (P := fun m => 1 ≤ m ∧ m ≤ e ∧ ¬ (A.rule m).firm (A.special q m).lv) ⟨i, a, b, c⟩
            exact ex ⟨j, j1, by omega, j3, fun m a h => Classical.byContradiction fun c => by have := mn m ⟨a, by omega, c⟩; omega, fun m h => efree m (by omega)⟩
          obtain ⟨i, i1, i2, i3⟩ := ne e e1 e2 efirm
          have to : Reach d A (A.special q) 0 (fun p => some (inp n ((n + 1) / 2) p)) (e + 1) fun _ => some 1 := by
            rcases Nat.eq_zero_or_pos e with z | z
            · subst z; exact .one (goes_const hn here.2)
            · have fe := efirm e z (Nat.le_refl _)
              obtain ⟨k, _, k2, _, _, hk⟩ := both (R := A.rule e) f (lw e (by omega)) ⟨one e (by omega), L.one_le (by omega)⟩ ⟨fe.2.1, L.two_le (by omega)⟩
              exact (mixto z (by omega) efree (fun m a h => efirm m a (by omega)) (pat n k (some 1) (some 0)) fun p => by by_cases c : p.val < k <;> simp [pat, c]).step
                (goes_const hn (hk _ (mix_pat (by omega))).2)
          exact quiet_early hn L lw i2 (to.trans (reach_all hn 1 i1 (fun m h => lw m (by omega)) fun m _ h => ⟨one m (by omega), L.one_le (by omega)⟩)) (solo_blank hn L dn hd (lw i (by omega)) i3)
        · have free : ∀ m, m < A.ir → (A.special q m).same = false := fun m h => by
            cases c : (A.special q m).same with | false => rfl | true => exact absurd ⟨m, h, c⟩ es
          have allfirm : ∀ i, 1 ≤ i → i < A.ir → (A.rule i).firm (A.special q i).lv := fun i a b => Classical.byContradiction fun c => by
            obtain ⟨j, ⟨j1, j2, j3⟩, mn⟩ := least_num (P := fun m => 1 ≤ m ∧ m < A.ir ∧ ¬ (A.rule m).firm (A.special q m).lv) ⟨i, a, b, c⟩
            exact ex ⟨j, j1, by omega, j3, fun m a h => Classical.byContradiction fun c => by have := mn m ⟨a, by omega, c⟩; omega, fun m h => free m (by omega)⟩
          refine ⟨_, mixto L.ir0 (Nat.le_refl _) free allfirm (fun p => some (inp n ((n + 1) / 2) p)) fun p => by by_cases c : p.val < (n + 1) / 2 <;> simp [inp, c],
            (Reach.one (goes_const hn (can_none_two hn (v := 1) (w := 0) (a := (n + 1) / 2) (b := n - (n + 1) / 2) (c := 0) (by omega) (by rw [m.1]; exact Nat.le_refl _) (by rw [m.2]; exact Nat.le_refl _) (Nat.zero_le _) (by omega) (by omega)
              (line_none.2 (Or.inl L.two_ir)) ?_))).trans (reach_none hn ir lw), rfl⟩
          rw [Nat.add_zero, show (n + 1) / 2 + (n - (n + 1) / 2) = n by omega, slot_n hn]; exact lw _ ir
    · have o1 : (A.special q 0).lv < (A.rule 0).one := Nat.lt_of_not_le fun c => o (Or.inl c)
      have o2 : ¬ A.fits d (A.special q 0).lv := fun c => o (Or.inr c)
      have bl : ∀ {k : Nat}, k ≤ n → need d n (A.special q 0).lv ≤ k → Quiet d A (A.special q) (inp n k) (inp n k) := fun {k} kn h =>
        quiet_early hn L lw L.ir0 .refl (can_none_one hn (v := 1) (w := 0) (a := need d n (A.special q 0).lv) (c := 0) (by omega) (by rw [(mix_inp kn).1]; exact h) (Nat.zero_le _)
          (by rw [slot_need_eq dn hd]; omega) (slot_need hn hd _))
      by_cases c : need d n (A.special q 0).lv ≤ (n + 1) / 2
      · exact done (bl (by omega) c)
      · have le := need_mono (d := d) (n := n) l0
        have m' := mix_inp (n := n) (k := need d n (A.special q 0).lv) (by omega)
        refine ⟨need d n (A.special q 0).lv, by omega, by omega, again f L two one (by omega) l0 (open_of f L two one l0 fun c => o2 c.2) m', ?_, bl (by omega) (Nat.le_refl _)⟩
        obtain ⟨op, e⟩ := line_some two (L.two_le L.r0)
        cases op with
        | min => exact absurd e (sm d (Nat.le_refl _) (L.lv_le L.r0))
        | smor =>
          refine can_two hn (v := 1) (w := 0) (o := .smor) (by omega) (by rw [m'.1]; exact Nat.le_refl _) (by rw [m'.2]; exact Nat.le_refl _) (by omega) (by omega) ?_ ?_ (by show _ ∨ _; omega)
          · rw [show need d n (A.special q 0).lv + (n - need d n (A.special q 0).lv) = n by omega, slot_n hn]; exact e
          · rw [show need d n (A.special q 0).lv + (n - need d n (A.special q 0).lv) = n by omega, slot_n hn]; exact L.lv_le L.r0
  · exact done (quiet_early hn L lw L.ir0 .refl (can_blank f m (by omega) (by omega) l0 (by omega) (pl' 0 L.ir0)))
end
end Wide
