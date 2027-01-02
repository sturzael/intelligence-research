import Moves
/-! If the text of an algorithm is not safe, two machines can decide differently. Lean 4.24.0, no Mathlib. -/
set_option linter.unusedSectionVars false
namespace Wide
variable {d n : Nat} {A : Alg}

/-! ### Levels never exceed `d` -/
theorem lowest_le {d : Nat} : ∀ {L : List (Nat × Op)}, (∀ l, l ∈ L → l.1 < d) → lowest L ≤ d
  | [], _ => Nat.zero_le _
  | l :: L, h => by
    have a := h l (by simp); have b := lowest_le (L := L) fun x hx => h x (by simp [hx])
    simp only [lowest]; split <;> omega
theorem Legal.one_le (L : Legal d A) {i : Nat} (h : i < A.r) : (A.rule i).one ≤ d := by
  rw [Rule.one]; cases e : (A.rule i).uni with | none => exact Nat.zero_le _ | some k => exact L.uni_lt i h k e
theorem Legal.two_le (L : Legal d A) {i : Nat} (h : i < A.r) : (A.rule i).two ≤ d := lowest_le (L.mult_lt i h)
theorem Legal.lv_le (L : Legal d A) {i : Nat} (h : i < A.r) : (A.always i).lv ≤ d := by
  rw [Net.lv]; cases e : (A.always i).hear with | none => exact Nat.zero_le _ | some k => exact L.always_lt i h k e
theorem Legal.sp_le (L : Legal d A) {j i : Nat} (hj : j < A.k) (h : i < A.r) : (A.special j i).lv ≤ d := by
  rw [Net.lv]; cases e : (A.special j i).hear with | none => exact Nat.zero_le _ | some k => exact L.special_lt j hj i h k e
theorem Legal.lv_mono (L : Legal d A) {j i : Nat} (hj : j < A.k) (h : i < A.r) : (A.always i).lv ≤ (A.special j i).lv := by
  rw [Net.lv, Net.lv]; cases e : (A.always i).hear with
  | none => exact Nat.zero_le _
  | some k => obtain ⟨k', a, b⟩ := L.implies j hj i h k e; rw [a]; exact Nat.succ_le_succ b
theorem Legal.two_ir (L : Legal d A) : (A.rule A.ir).two = 0 := by rw [Rule.two, L.no_mult]; rfl
theorem Legal.two0_le (L : Legal d A) (r0 : 0 < A.r) : A.two0 ≤ d := Nat.max_le.2 ⟨L.two_le r0, L.lv_le r0⟩
theorem Legal.ir0 (L : Legal d A) : 0 < A.ir := L.ir_pos
theorem Legal.r0 (L : Legal d A) : 0 < A.r := Nat.lt_trans L.ir_pos L.ir_lt

/-- No fault of rounding with `d + 1` machines, see `Rule.plain`. -/
def Alg.plain (A : Alg) : Prop := ∀ i, i < A.ir → (A.rule i).plain (A.always i).lv ∧ ∀ j, j < A.k → (A.rule i).plain (A.special j i).lv

/-! ### Any phase can happen -/
theorem reach_any (hn : 0 < n) {w : Nat → Net} {i j : Nat} (ij : i ≤ j) (lw : ∀ m, m < j → (w m).lv ≤ d) (x : Fin n → Vote) : ∃ y, Reach d A w i x j y := by
  induction ij with
  | refl => exact ⟨x, .refl⟩
  | @step j _ ih =>
    obtain ⟨y, hy⟩ := ih fun m h => lw m (by omega)
    obtain ⟨u, hu⟩ := gives_total d (A.rule j) y fun _ => true
    exact ⟨_, hy.step (goes_const hn ⟨_, by rw [count_true, slot_n hn]; exact lw j (Nat.lt_succ_self _), hu⟩)⟩
theorem phase_any (hn : 0 < n) (L : Legal d A) {w : Nat → Net} (lw : ∀ m, m < A.r → (w m).lv ≤ d) (i : Fin n → Nat) : ∃ i' o, Phase d A w i i' o := by
  obtain ⟨y, h⟩ := reach_any (A := A) hn (Nat.zero_le A.ir) (fun m h => lw m (Nat.lt_trans h L.ir_lt)) fun p => some (i p)
  obtain ⟨o, h'⟩ := reach_any (A := A) hn (Nat.le_of_lt L.ir_lt) lw y
  exact ⟨_, o, y, h, h', rfl⟩

/-! ### Inputs 0 and 1 -/
/-- The first `k` machines have input 1, the others 0. -/
def inp (n k : Nat) : Fin n → Nat := fun p => if p.val < k then 1 else 0
theorem inp_pat (k : Nat) : (fun p => some (inp n k p)) = pat n k (some 1) (some 0) := funext fun p => by by_cases c : p.val < k <;> simp [inp, pat, c]
theorem mix_inp {k : Nat} (h : k ≤ n) : Mix k fun p => some (inp n k p) := by rw [inp_pat]; exact mix_pat h
theorem inp_more (k k' : Nat) : (fun p => (pat n k (some 1) none p).getD (inp n k' p)) = inp n (max k k') := funext fun p => by
  by_cases c : p.val < k <;> by_cases c' : p.val < k' <;> simp [inp, pat, c, c'] <;> omega

/-- From a field where machines hold `v` or nothing, just enough of them, both can be written. -/
theorem can_few {R : Rule} {M : Nat} (f : Fit d n M) (v : Nat) {l : Nat} (ld : l ≤ d) (o1 : 1 ≤ R.one) (o2 : R.one ≤ d) :
    Can d R l (pat n (need d n R.one) (some v) none) (some v) ∧ Can d R l (pat n (need d n R.one) (some v) none) none := by
  have hd := f.pos; have hn : 0 < n := by have := f.more; omega
  have top := need_top f.more hd; have le := need_mono (d := d) (n := n) o2; have pos := need_pos (d := d) (n := n) o1; have ln := need_mono (d := d) (n := n) ld
  obtain ⟨n1, n2, _⟩ := num_pat (n := n) (k := need d n R.one) (u := some v) (u' := none) (by omega) (by simp)
  exact ⟨can_one hn (v := v) (w := v + 1) (a := need d n R.one) (c := n - need d n R.one) (by omega) (by omega) (by omega) o1 (slot_need hn hd _) ((need_le hn hd).2 (by omega)),
    can_none_one hn (v := v) (w := v + 1) (a := need d n R.one - 1) (c := n - need d n R.one) (by omega) (by omega) (by omega) (fun c => by have := (need_le hn hd).1 c.2; omega) ((need_le hn hd).2 (by omega))⟩

/-- A share of level `k` does not make a value safe. -/
def Alg.open_ (d n : Nat) (A : Alg) (k : Nat) : Prop :=
  A.one0 + k ≤ d + 1 ∨ A.two0 + 2 * k ≤ 2 * d + 2 ∨ ∃ s, 2 ≤ s ∧ s ≤ n ∧ (A.always 0).lv ≤ slot d n s ∧ (A.rule 0).line (slot d n s) = some .min

section
variable (f : Fit d n A.two0) (L : Legal d A) (two : 1 ≤ (A.rule 0).two) (one : ∀ i, i < A.r → 1 ≤ (A.rule i).one)
include f L two one

theorem open_of {k : Nat} (kd : k ≤ d) (h : ¬ ((∀ l, l ≤ d → (A.always 0).lv ≤ l → (A.rule 0).line l ≠ some .min) ∧ A.fits d k)) : A.open_ d n k := by
  have hd := f.pos; have dn : d ≤ n := by have := f.more; omega
  by_cases s : ∀ l, l ≤ d → (A.always 0).lv ≤ l → (A.rule 0).line l ≠ some .min
  · have : ¬ A.fits d k := fun c => h ⟨s, c⟩
    unfold Alg.fits at this; unfold Alg.open_; omega
  · simp only [Classical.not_forall, Classical.not_not] at s; obtain ⟨l, ld, hl, e⟩ := s
    by_cases l2 : 2 ≤ l
    · refine Or.inr (Or.inr ⟨need d n l, ?_, ?_, ?_, ?_⟩)
      · have a := need_mono (d := d) (n := n) l2; have b := need_next (d := d) (n := n) dn hd 1; have c := need_pos (d := d) (n := n) (Nat.le_refl 1); simp only [Nat.reduceAdd] at b; omega
      · have := need_top f.more hd; have := need_mono (d := d) (n := n) ld; omega
      · rw [slot_need_eq dn hd]; exact hl
      · rw [slot_need_eq dn hd]; exact e
    · have := line_le e; refine Or.inr (Or.inl ?_); unfold Alg.two0; omega

/-- **Then the other value can still win.** -/
theorem again {k : Nat} (k1 : 1 ≤ k) (kd : k ≤ d) (o : A.open_ d n k) {x : Fin n → Vote} (m : Mix (need d n k) x) : Can d (A.rule 0) (A.always 0).lv x (some 0) := by
  have hd := f.pos; have hn : 0 < n := by have := f.more; omega
  have o1 := one 0 L.r0
  have top := need_top f.more hd; have le := need_mono (d := d) (n := n) kd; have pos := need_pos (d := d) (n := n) k1
  have a1 : (A.rule 0).one ≤ A.one0 := Nat.le_max_left _ _; have a2 : (A.always 0).lv ≤ A.one0 := Nat.le_max_right _ _
  have b1 : (A.rule 0).two ≤ A.two0 := Nat.le_max_left _ _; have b2 : (A.always 0).lv ≤ A.two0 := Nat.le_max_right _ _
  have td : A.two0 ≤ d := Nat.max_le.2 ⟨L.two_le L.r0, L.lv_le L.r0⟩
  have any : ∀ {a b : Nat}, a ≤ n - need d n k → b ≤ need d n k → 1 ≤ b → b ≤ a → A.two0 ≤ slot d n (a + b) → Can d (A.rule 0) (A.always 0).lv x (some 0) := fun {a b} h1 h2 h3 h4 h5 => by
    obtain ⟨op, h⟩ := line_some two (Nat.le_trans b1 h5)
    exact can_two hn (v := 0) (w := 1) (by omega) (by rw [m.2]; exact h1) (by rw [m.1]; exact h2) (by omega) h3 h (Nat.le_trans b2 h5) (by cases op <;> simp <;> omega)
  rcases o with o | o | ⟨s, s2, sn, sl, e⟩
  · have := need_two f.more (Nat.le_trans o1 a1) k1 o
    exact can_one hn (v := 0) (w := 1) (a := need d n A.one0) (c := 0) (by omega) (by rw [m.2]; omega) (Nat.zero_le _) o1 (Nat.le_trans a1 (slot_need hn hd _)) (Nat.le_trans a2 (slot_need hn hd _))
  · have h := f.half k k1 kd o
    by_cases c : need d n k ≤ n - need d n k
    · exact any (Nat.le_refl _) (Nat.le_refl _) pos c (by rw [show n - need d n k + need d n k = n by omega, slot_n hn]; exact td)
    · exact any (a := n - need d n k) (b := n - need d n k) (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) ((need_le hn hd).2 (by omega))
  · obtain ⟨a, b, h⟩ : ∃ a b, a + b = s ∧ 1 ≤ a ∧ 1 ≤ b ∧ a ≤ n - need d n k ∧ b ≤ need d n k :=
      if c : s ≤ need d n k then ⟨1, s - 1, by omega⟩ else ⟨s - min (need d n k) (s - 1), min (need d n k) (s - 1), by omega⟩
    exact can_two hn (v := 0) (w := 1) (a := a) (b := b) (by omega) (by rw [m.2]; omega) (by rw [m.1]; omega) (by omega) (by omega) (by rw [h.1]; exact e) (by rw [h.1]; exact sl) (by show 0 < 1; omega)

/-- If the first round can give 0, everybody can decide 0. -/
theorem finish {i : Fin n → Nat} (c : Can d (A.rule 0) (A.always 0).lv (fun p => some (i p)) (some 0)) : ∃ i', Phase d A A.always i i' fun _ => some 0 := by
  have hn : 0 < n := by have := f.more; omega
  have ir := L.ir_lt
  have a := (Reach.one (goes_const hn c)).trans (reach_all (A := A) (w := A.always) hn 0 L.ir0 (fun m h => L.lv_le (by omega)) fun m _ h => ⟨one m (by omega), L.one_le (by omega)⟩)
  exact ⟨_, _, a, reach_all hn 0 (Nat.le_of_lt ir) (fun m h => L.lv_le h) (fun m _ h => ⟨one m h, L.one_le h⟩), rfl⟩

/-- The first phase: machine 0 decides 1, the others nothing. -/
def oneDecides : Fin n → Vote := pat n 1 (some 1) none

/-- If everybody can keep a value up to the new input, a share of level `k` may have input 1 afterwards. -/
theorem first_mix {k : Nat} (k1 : (A.rule A.ir).one ≤ k) (k2 : (A.always A.ir).lv ≤ k) (kd : k ≤ d) (tw : ∀ m, 1 ≤ m → m < A.ir → 1 ≤ (A.rule m).two)
    {i : Fin n → Nat} (c0 : Can d (A.rule 0) (A.always 0).lv (fun p => some (i p)) (some 0)) (c1 : Can d (A.rule 0) (A.always 0).lv (fun p => some (i p)) (some 1)) :
    Phase d A A.always i (inp n (need d n k)) (pat n 1 (some 1) none) := by
  have hd := f.pos; have hn : 0 < n := by have := f.more; omega
  have ir := L.ir_lt; have o := one A.ir ir
  have top := need_top f.more hd; have le := need_mono (d := d) (n := n) kd; have pos := need_pos (d := d) (n := n) (Nat.le_trans o k1)
  have m := mix_pat (n := n) (k := need d n k) (by omega)
  refine ⟨pat n (need d n k) (some 1) (some 0), reach_mix f L.ir0 (fun m h => L.lv_le (by omega)) (fun m _ h => L.always_free m (by omega))
      (fun m a h => ⟨⟨one m (by omega), L.one_le (by omega)⟩, tw m a h, L.two_le (by omega)⟩) c0 c1 _ fun p => ?_,
    reach_some_none f.more hd 1 ir (fun m h => L.lv_le h) (fun m _ h => L.always_free m h) (fun m _ h => ⟨one m h, L.one_le h⟩) ?_ ?_ _ fun p => ?_, ?_⟩
  · by_cases c : p.val < need d n k <;> simp [pat, c]
  · exact can_one hn (w := 0) (a := need d n k) (c := 0) (by omega) (by rw [m.1]; exact Nat.le_refl _) (Nat.zero_le _) o (Nat.le_trans k1 (slot_need hn hd k)) (Nat.le_trans k2 (slot_need hn hd k))
  · refine can_none_two hn (v := 1) (w := 0) (a := need d n k) (b := n - need d n k) (c := 0) (by omega) (by rw [m.1]; exact Nat.le_refl _) (by rw [m.2]; exact Nat.le_refl _) (Nat.zero_le _) pos (by omega)
      (line_none.2 (Or.inl L.two_ir)) ?_
    rw [Nat.add_zero, show need d n k + (n - need d n k) = n by omega, slot_n hn]; exact L.lv_le ir
  · by_cases c : p.val < 1 <;> simp [pat, c]
  · funext p; by_cases c : p.val < need d n k <;> simp [inp, pat, c]

/-- If machines can be made to write 1 or nothing in some round before the new input, just enough ones are left for a decision. -/
theorem first_few {j k0 : Nat} (jr : j < A.ir) {x : Fin n → Vote} (re : Reach d A A.always 0 (fun p => some (inp n k0 p)) j x)
    (c1 : Can d (A.rule j) (A.always j).lv x (some 1)) (c2 : Can d (A.rule j) (A.always j).lv x none) :
    Phase d A A.always (inp n k0) (inp n (max (need d n (A.rule A.ir).one) k0)) (pat n 1 (some 1) none) := by
  have hd := f.pos; have ir := L.ir_lt
  have c := can_few f 1 (L.lv_le ir) (one A.ir ir) (L.one_le ir)
  refine ⟨pat n (need d n (A.rule A.ir).one) (some 1) none, re.trans (reach_some_none f.more hd 1 jr (fun m h => L.lv_le (by omega)) (fun m _ h => L.always_free m (by omega))
      (fun m _ h => ⟨one m (by omega), L.one_le (by omega)⟩) c1 c2 _ fun p => ?_),
    reach_some_none f.more hd 1 ir (fun m h => L.lv_le h) (fun m _ h => L.always_free m h) (fun m _ h => ⟨one m h, L.one_le h⟩) c.1 c.2 _ fun p => ?_, (inp_more _ _).symm⟩
  · by_cases c : p.val < need d n (A.rule A.ir).one <;> simp [pat, c]
  · by_cases c : p.val < 1 <;> simp [pat, c]

/-- **An unsafe algorithm can disagree**: first machine 0 alone decides 1, then all the others decide 0. -/
theorem can_disagree (pl : 2 * d ≤ n ∨ A.plain) (h : ¬ A.safe d) :
    ∃ i i' i'' : Fin n → Nat, Phase d A A.always i i' (pat n 1 (some 1) none) ∧ Phase d A A.always i' i'' fun _ => some 0 := by
  have hd := f.pos; have hn : 0 < n := by have := f.more; omega
  have ir := L.ir_lt; have o := one A.ir ir; have od := L.one_le ir
  have top := need_top f.more hd
  have pl' : ∀ i, i < A.ir → 2 * d ≤ n ∨ (A.rule i).plain (A.always i).lv := fun i hi => pl.imp id fun q => (q i hi).1
  obtain ⟨k0, k1, k2, k3, k4, hk⟩ := both (R := A.rule 0) (l := (A.always 0).lv) f (L.lv_le L.r0) ⟨one 0 L.r0, L.one_le L.r0⟩ ⟨two, L.two_le L.r0⟩
  have hk0 := hk _ (mix_inp (Nat.le_of_lt k2))
  have op : A.open_ d n (A.rule A.ir).one := open_of f L two one od fun c => h ⟨two, one, c.1, Or.inl c.2⟩
  have le1 := need_mono (d := d) (n := n) od
  -- after `first_few` from `k0`
  have fin2 : ∀ {j : Nat} {x : Fin n → Vote}, j < A.ir → Reach d A A.always 0 (fun p => some (inp n k0 p)) j x → Can d (A.rule j) (A.always j).lv x (some 1) → Can d (A.rule j) (A.always j).lv x none →
      ∃ i i' i'' : Fin n → Nat, Phase d A A.always i i' (pat n 1 (some 1) none) ∧ Phase d A A.always i' i'' fun _ => some 0 := fun {j x} jr re c1 c2 => by
    refine ⟨_, _, _, first_few f L two one jr re c1 c2, (finish f L two one ?_).choose_spec⟩
    rcases Nat.le_total k0 (need d n (A.rule A.ir).one) with c | c
    · rw [Nat.max_eq_left c]; exact again f L two one o od op (mix_inp (by omega))
    · rw [Nat.max_eq_right c]; exact hk0.1
  by_cases fa : ∀ m, 1 ≤ m → m < A.ir → (A.rule m).firm (A.always m).lv
  · let k := max (A.rule A.ir).one (A.always A.ir).lv
    have kd : k ≤ d := Nat.max_le.2 ⟨od, L.lv_le ir⟩
    have k1' : 1 ≤ k := Nat.le_trans o (Nat.le_max_left _ _)
    by_cases b : A.open_ d n k
    · have le2 := need_mono (d := d) (n := n) kd
      exact ⟨_, _, _, first_mix f L two one (k := k) (Nat.le_max_left _ _) (Nat.le_max_right _ _) kd (fun m a b => (fa m a b).2.1) hk0.1 hk0.2,
        (finish f L two one (again f L two one k1' kd b (mix_inp (by omega)))).choose_spec⟩
    · have sf := Classical.not_not.1 (mt (open_of f L two one kd) b)
      have nf : ¬ A.fits d (A.rule A.ir).one := fun c => h ⟨two, one, sf.1, Or.inl c⟩
      have fH : A.fits d (A.always A.ir).lv := by
        rcases Nat.le_total (A.always A.ir).lv (A.rule A.ir).one with c | c
        · exact absurd (by have := sf.2; rwa [show k = (A.rule A.ir).one from Nat.max_eq_left c] at this) nf
        · have := sf.2; rwa [show k = (A.always A.ir).lv from Nat.max_eq_right c] at this
      have nop : ¬ A.opens d (A.always 0).lv := fun c => h ⟨two, one, sf.1, Or.inr ⟨⟨c, fa⟩, fH⟩⟩
      have sm : (A.rule 0).line d = some .smor := by
        obtain ⟨op, e⟩ := line_some two (L.two_le L.r0)
        cases op with | smor => exact e | min => exact absurd e (sf.1 d (Nat.le_refl _) (L.lv_le L.r0))
      by_cases t : (A.rule 0).two ≤ (A.always 0).lv
      · have t1 : (A.always 0).lv < (A.rule 0).one := Nat.lt_of_not_le fun c => nop ⟨t, Or.inl c⟩
        have t2 : ¬ A.fits d (A.always 0).lv := fun c => nop ⟨t, Or.inr c⟩
        rcases Nat.lt_or_ge k0 (need d n (A.always 0).lv) with c | c
        · have hl := L.lv_le L.r0; have le3 := need_mono (d := d) (n := n) hl
          have m := mix_inp (n := n) (k := need d n (A.always 0).lv) (by omega)
          refine ⟨_, _, _, first_few f L two one (k0 := need d n (A.always 0).lv) L.ir0 .refl ?_ ?_, (finish f L two one ?_).choose_spec⟩
          · refine can_two hn (v := 1) (w := 0) (o := .smor) (by omega) (by rw [m.1]; exact Nat.le_refl _) (by rw [m.2]; exact Nat.le_refl _) (by omega) (by omega) ?_ ?_ (by show _ ∨ _; omega)
            · rw [show need d n (A.always 0).lv + (n - need d n (A.always 0).lv) = n by omega, slot_n hn]; exact sm
            · rw [show need d n (A.always 0).lv + (n - need d n (A.always 0).lv) = n by omega, slot_n hn]; exact hl
          · refine can_none_one hn (v := 1) (w := 0) (a := need d n (A.always 0).lv) (c := 0) (by omega) (by rw [m.1]; exact Nat.le_refl _) (Nat.zero_le _) ?_ (slot_need hn hd _)
            rw [slot_need_eq (by have := f.more; omega) hd]; omega
          · rcases Nat.le_total (need d n (A.always 0).lv) (need d n (A.rule A.ir).one) with c | c
            · rw [Nat.max_eq_left c]; exact again f L two one o od op (mix_inp (by omega))
            · rw [Nat.max_eq_right c]; exact again f L two one (by omega) hl (open_of f L two one hl fun c => t2 c.2) (mix_inp (by omega))
        · refine fin2 L.ir0 .refl hk0.2 (can_none_one hn (v := 1) (w := 0) (a := need d n (A.always 0).lv) (c := 0) (by omega) (by rw [(mix_inp (Nat.le_of_lt k2)).1]; exact c) (Nat.zero_le _) ?_ (slot_need hn hd _))
          rw [slot_need_eq (by have := f.more; omega) hd]; omega
      · exact fin2 L.ir0 .refl hk0.2 (can_blank f (mix_inp (Nat.le_of_lt k2)) k1 k2 (L.lv_le L.r0) (by omega) (pl' 0 L.ir0))
  · simp only [Classical.not_forall] at fa; obtain ⟨m, m1, m2, m3⟩ := fa
    obtain ⟨j, ⟨j1, j2, j3⟩, mn⟩ := least_num (P := fun m => 1 ≤ m ∧ m < A.ir ∧ ¬ (A.rule m).firm (A.always m).lv) ⟨m, m1, m2, m3⟩
    have n3 := f.two
    have s := (soft f (L.lv_le (by omega)) ⟨one j (by omega), L.one_le (by omega)⟩ j3 (pl' j j2) (mix_pat (n := n) (k := n - 1) (by omega))).1 rfl
    refine fin2 j2 (reach_mix f j1 (fun m h => L.lv_le (by omega)) (fun m _ h => L.always_free m (by omega)) (fun m a h => ?_) hk0.1 hk0.2 _ fun p => ?_) s.1 s.2
    · have : (A.rule m).firm (A.always m).lv := Classical.byContradiction fun c => by have := mn m ⟨a, by omega, c⟩; omega
      exact ⟨⟨one m (by omega), L.one_le (by omega)⟩, this.2.1, L.two_le (by omega)⟩
    · by_cases c : p.val < n - 1 <;> simp [pat, c]
end
end Wide
