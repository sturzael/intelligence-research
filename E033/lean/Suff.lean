import Heard
/-!
A good algorithm solves consensus with every number of machines. The conditions are first stated for one number `n` of machines (`GoodAt`), because some algorithms
meet them for a few numbers only. Lean 4.24.0, no Mathlib.
-/
set_option linter.unusedSectionVars false
namespace Wide
variable {d n : Nat} {A : Alg}

/-- Two groups with these levels can't both exist. -/
def Alg.fitsAt (d n : Nat) (A : Alg) (k : Nat) : Prop :=
  (∀ a b, A.one0 ≤ slot d n a → k ≤ slot d n b → n < a + b) ∧ ∀ a b, A.two0 ≤ slot d n a → k ≤ slot d n b → 2 * n < a + 2 * b
theorem Alg.fits.at (hn : 0 < n) {k : Nat} (f : A.fits d k) : A.fitsAt d n k := by
  constructor <;> intro a b ha hb
  · refine Nat.lt_of_not_le fun h => ?_
    have := two_fit (d := d) hn h; have := f.1; omega
  · have p : 2 * k ≤ d + d + 2 ∨ True := Or.inr trivial
    have f2 := f.2
    have q : 1 ≤ A.two0 ∨ A.two0 = 0 := by omega
    have mul : ∀ {k c : Nat}, k ≤ slot d n c → k * n ≤ d * c + n := fun {k c} h => by
      cases k with
      | zero => omega
      | succ k => have := (lt_slot hn).1 (Nat.lt_of_succ_le h); rw [Nat.succ_mul]; omega
    have mul' : ∀ {k c : Nat}, 1 ≤ k → k ≤ slot d n c → k * n < d * c + n := fun {k c} h1 h => by
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have := (lt_slot hn).1 (Nat.lt_of_succ_le h); rw [Nat.succ_mul]; omega
    have m1 := mul ha; have m2 := mul hb
    have tot : (2 * d + 3) * n ≤ (A.two0 + 2 * k) * n := Nat.mul_le_mul_right n f2
    have strict : A.two0 * n + 2 * (k * n) < d * a + n + 2 * (d * b + n) := by
      rcases q with q | q
      · have := mul' q ha; omega
      · have := mul' (k := k) (by omega) hb; omega
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at tot
    have e1 : d * (2 * n) = 2 * (d * n) := Nat.mul_left_comm d 2 n
    have e2 : d * (a + 2 * b) = d * a + 2 * (d * b) := by rw [Nat.mul_add, Nat.mul_left_comm d 2 b]
    exact Nat.lt_of_mul_lt_mul_left (a := d) (by omega)

def Alg.opensAt (d n : Nat) (A : Alg) (h : Nat) : Prop := (A.rule 0).two ≤ h ∧ ((A.rule 0).one ≤ h ∨ A.fitsAt d n h)
def Alg.unifierAt (d n : Nat) (A : Alg) (w : Nat → Net) : Prop :=
  A.opensAt d n (w 0).lv ∧ ∃ e, e < A.ir ∧ (w e).same = true ∧ (∀ i, 1 ≤ i → i ≤ e → (A.rule i).firmAt d n (w i).lv) ∧ ∀ i, e < i → i < A.ir → (A.rule i).solo (w i).lv
def Alg.steadyAt (d n : Nat) (A : Alg) : Prop := A.opensAt d n (A.always 0).lv ∧ ∀ i, 1 ≤ i → i < A.ir → (A.rule i).firmAt d n (A.always i).lv

structure Alg.GoodAt (d n : Nat) (A : Alg) : Prop where
  two : 1 ≤ (A.rule 0).two
  one : ∀ i, i < A.r → 1 ≤ (A.rule i).one
  smor : ∀ l, l ≤ d → (A.always 0).lv ≤ l → (A.rule 0).line l ≠ some .min
  share : A.fitsAt d n (A.rule A.ir).one ∨ (A.steadyAt d n ∧ A.fitsAt d n (A.always A.ir).lv)
  live : ∃ i j, i ≤ j ∧ j < A.k ∧ A.unifierAt d n (A.special i) ∧ A.decider (A.special j)

theorem Alg.opens.at (hn : 0 < n) {h : Nat} (o : A.opens d h) : A.opensAt d n h := ⟨o.1, o.2.imp id (·.at hn)⟩
theorem Alg.good.at (hn : 0 < n) (g : A.good d) : A.GoodAt d n := by
  obtain ⟨s, i, j, ij, jk, ⟨o, e, e1, e2, e3, e4⟩, de⟩ := g
  exact ⟨s.two, s.one, s.smor, s.share.imp (·.at hn) fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a.at hn, fun i h h' => (b i h h').at⟩, c.at hn⟩,
    i, j, ij, jk, ⟨o.at hn, e, e1, e2, fun i h h' => (e3 i h h').at, e4⟩, de⟩

/-! ### Safe values -/
/-- How many machines have another input than `v`. -/
def others (v : Nat) (i : Fin n → Nat) : Nat := count fun p => !(i p == v)
/-- So few that the first round can only give `v`. -/
def Alg.lock (d : Nat) (A : Alg) (v : Nat) (i : Fin n → Nat) : Prop := ¬ A.one0 ≤ slot d n (others v i) ∧ ∀ s, A.two0 ≤ slot d n s → 2 * others v i < s

theorem lock_of {v k : Nat} {i : Fin n → Nat} (f : A.fitsAt d n k) (h : k ≤ slot d n (count fun p => i p == v)) : A.lock d v i := by
  have e := count_not fun p => i p == v
  refine ⟨fun c => ?_, fun s hs => ?_⟩
  · have := f.1 _ _ c h; unfold others at this; omega
  · have := f.2 _ _ hs h; unfold others; omega
theorem lock_mono {v : Nat} {i j : Fin n → Nat} (h : A.lock d v i) (m : ∀ p, i p = v → j p = v) : A.lock d v j := by
  have l : others v j ≤ others v i := count_mono fun p => by simp; exact fun a b => a (m p b)
  exact ⟨fun c => h.1 (Nat.le_trans c (slot_mono l)), fun s hs => by have := h.2 s hs; omega⟩

/-- **The first round keeps a safe value safe.** -/
theorem lock_first (hn : 0 < n) (sm : ∀ l, l ≤ d → (A.always 0).lv ≤ l → (A.rule 0).line l ≠ some .min) {v : Nat} {i : Fin n → Nat} (h : A.lock d v i)
    {S : Fin n → Bool} (ok : (A.always 0).lv ≤ slot d n (count S)) {u : Vote} (g : (A.rule 0).gives d (fun p => some (i p)) S u) : ∀ w, u = some w → w = v := by
  rintro w rfl
  have sz : size (fun p => some (i p)) S = count S := size_full fun p => by simp
  refine Classical.byContradiction fun ne => ?_
  rcases g with ⟨_, o, k⟩ | ⟨_, o, ho, is⟩
  · have k := (one_ok hn).1 k; rw [sz] at k
    have : count S ≤ others v i := count_mono fun q hq => by
      have := o (i q) ⟨q, hq, rfl⟩; simp [this, ne]
    have := slot_mono (d := d) (n := n) this
    have q := h.1; unfold Alg.one0 at q; omega
  · rw [pick_line hn, sz] at ho
    have lo := line_le ho
    have big := h.2 (count S) (by unfold Alg.two0; omega)
    have tw : times (fun p => some (i p)) S w ≤ others v i := count_mono fun q => by simp; rintro _ e; rw [e]; exact ne
    have tv : count S ≤ times (fun p => some (i p)) S v + others v i := by
      rw [count_split S fun q => i q == v]
      exact Nat.add_le_add (Nat.le_of_eq (count_congr fun q => by simp)) (count_mono fun q => by simp)
    cases o with
    | min => exact sm _ (slot_le hn (count_le _)) ok ho
    | smor =>
      have pv : hears (fun p => some (i p)) S v := times_pos.1 (by omega)
      have := is.2 v pv; omega

/-! ### One phase of a run -/
section
variable {R : Run d n A}
/-- From here on only `v` occurs in the phase. -/
theorem only_on {t v i : Nat} (h : only v (R.field t i)) : ∀ j, i ≤ j → j ≤ A.r → only v (R.field t j) := by
  intro j ij; induction ij with
  | refl => exact fun _ => h
  | @step j _ ih => exact fun l p w e => only_gives (ih (by omega)) (R.step t j p (by omega)) w e
/-- From here on all hold `v`, up to round `m`, if the rounds are solo-safe. -/
theorem all_on (hn : 0 < n) {w : Nat → Net} {t v i m : Nat} (k : R.keeps w t) (h : ∀ p, R.field t i p = some v) (mr : m ≤ A.r)
    (so : ∀ j, i ≤ j → j < m → (A.rule j).solo (w j).lv) : ∀ j, i ≤ j → j ≤ m → ∀ p, R.field t j p = some v := by
  intro j ij; induction ij with
  | refl => exact fun _ => h
  | @step j ij ih => exact fun l p => gives_all hn (ih (by omega)) (so j ij (by omega)) (((net_ok hn).1 (k j (by omega))).1 p) (R.step t j p (by omega))
/-- From here on nobody holds a blank, if the rounds are firm. -/
theorem some_on (hn : 0 < n) {w : Nat → Net} {t i m : Nat} (k : R.keeps w t) (h : ∀ p, R.field t i p ≠ none) (mr : m ≤ A.r)
    (so : ∀ j, i ≤ j → j < m → (A.rule j).firmAt d n (w j).lv) : ∀ j, i ≤ j → j ≤ m → ∀ p, R.field t j p ≠ none := by
  intro j ij; induction ij with
  | refl => exact fun _ => h
  | @step j ij ih => exact fun l p => gives_some hn (ih (by omega)) (so j ij (by omega)) (((net_ok hn).1 (k j (by omega))).1 p) (R.step t j p (by omega))

theorem start_field (R : Run d n A) (t : Nat) : R.field t 0 = fun p => some (R.input t p) := funext fun p => R.start t p

variable (hn : 0 < n) (L : Legal d A) (al : ∀ t, R.keeps A.always t)
include hn L al

theorem lock_phase (sm : ∀ l, l ≤ d → (A.always 0).lv ≤ l → (A.rule 0).line l ≠ some .min) {t v : Nat} (h : A.lock d v (R.input t)) :
    (∀ j, 1 ≤ j → j ≤ A.r → only v (R.field t j)) ∧ A.lock d v (R.input (t + 1)) := by
  have r0 : 0 < A.r := Nat.lt_of_le_of_lt (Nat.zero_le _) L.ir_lt
  have o1 : only v (R.field t 1) := fun p w e => by
    have g := R.step t 0 p r0; rw [start_field R t] at g
    exact lock_first hn sm h (((net_ok hn).1 (al t 0 r0)).1 p) g w e
  have o := only_on o1
  refine ⟨o, lock_mono h fun p hp => ?_⟩
  rw [R.next]; cases e : R.field t A.ir p with
  | none => exact hp
  | some w => exact o _ L.ir_pos (Nat.le_of_lt L.ir_lt) p w e
theorem lock_run (sm : ∀ l, l ≤ d → (A.always 0).lv ≤ l → (A.rule 0).line l ≠ some .min) {t v : Nat} (h : A.lock d v (R.input t)) :
    ∀ s, t ≤ s → A.lock d v (R.input s) := by
  intro s ts; induction ts with
  | refl => exact h
  | step _ ih => exact (lock_phase hn L al sm ih).2

/-- If a promise opens the phase, then nobody has a blank after the first round, or a value was safe already. -/
theorem opening (two : 1 ≤ (A.rule 0).two) (one : 1 ≤ (A.rule 0).one) {w : Nat → Net} {t : Nat} (k : R.keeps w t) (o : A.opensAt d n (w 0).lv) :
    (∀ p, R.field t 1 p ≠ none) ∨ (A.fitsAt d n (w 0).lv ∧ (w 0).lv < (A.rule 0).one ∧ ∃ v, A.lock d v (R.input t)) := by
  have r0 : 0 < A.r := Nat.lt_of_le_of_lt (Nat.zero_le _) L.ir_lt
  refine Classical.or_iff_not_imp_left.2 fun h => ?_
  simp only [Classical.not_forall, Classical.not_not] at h; obtain ⟨p, hp⟩ := h
  have g := R.step t 0 p r0; rw [start_field R t, hp] at g
  have sz : size (fun p => some (R.input t p)) (R.heard t 0 p) = count (R.heard t 0 p) := size_full fun p => by simp
  have pr := ((net_ok hn).1 (k 0 r0)).1 p
  obtain ⟨q, hq⟩ := count_pos.1 (pos_of_slot hn (Nat.le_trans two (Nat.le_trans o.1 pr)))
  have hv : hears (fun p => some (R.input t p)) (R.heard t 0 p) (R.input t q) := ⟨q, hq, rfl⟩
  by_cases u : ∀ z, hears (fun p => some (R.input t p)) (R.heard t 0 p) z → z = R.input t q
  · have lt : ¬ (1 ≤ (A.rule 0).one ∧ (A.rule 0).one ≤ (w 0).lv) := fun c => g _ (takes_one hn hv u c.1 (by rw [sz]; exact Nat.le_trans c.2 pr))
    have f : A.fitsAt d n (w 0).lv := o.2.resolve_left fun c => lt ⟨one, c⟩
    have cm : count (R.heard t 0 p) ≤ count (fun p' => R.input t p' == R.input t q) := count_mono fun p' h' => by simp; exact u _ ⟨p', h', rfl⟩
    exact ⟨f, by omega, _, lock_of f (Nat.le_trans pr (slot_mono cm))⟩
  · simp only [Classical.not_forall] at u; obtain ⟨z, hz, ne⟩ := u
    obtain ⟨o', ho⟩ := line_some two (Nat.le_trans o.1 pr)
    obtain ⟨y, hy⟩ := op_total (x := fun p => some (R.input t p)) (S := R.heard t 0 p) o' ⟨_, hv⟩
    exact absurd (Or.inr ⟨⟨_, _, hz, hv, ne⟩, o', by rw [pick_line hn, sz]; exact ho, hy⟩) (g y)

/-! ### Agreement -/
variable (g : A.GoodAt d n)
include g

theorem two0_le : A.two0 ≤ d := by
  obtain ⟨o, ho⟩ : ∃ o, (A.rule 0).line d = some o := by
    cases e : (A.rule 0).line d with
    | some o => exact ⟨o, rfl⟩
    | none =>
      exfalso
      have r0 : 0 < A.r := Nat.lt_of_le_of_lt (Nat.zero_le _) L.ir_lt
      have a := List.find?_eq_none.1 (Option.map_eq_none_iff.1 e)
      have t := g.two
      cases m : (A.rule 0).mult with
      | nil => simp [Rule.two, m, lowest] at t
      | cons l _ => exact absurd (L.mult_lt 0 r0 l (by simp [m])) (by simpa using a l (by simp [m]))
  have h : (A.always 0).lv ≤ d := by
    rw [Net.lv]; cases e : (A.always 0).hear with
    | none => exact Nat.zero_le _
    | some k => exact L.always_lt 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) L.ir_lt) k e
  exact Nat.max_le.2 ⟨(line_le ho).2, h⟩
/-- Two different values are never both safe. -/
theorem lock_unique {v w : Nat} {i : Fin n → Nat} (a : A.lock d v i) (b : A.lock d w i) : v = w := by
  refine Classical.byContradiction fun ne => ?_
  have h := two0_le hn L al g
  have sn : slot d n n = d := slot_all hn
  have a2 := a.2 n (by omega); have b2 := b.2 n (by omega)
  have := count_not fun p => i p == v
  have : count (fun p => i p == v) ≤ others w i := count_mono fun p => by simp; rintro rfl; exact ne
  unfold others at *; omega

theorem deciding_round (t : Nat) : (∃ u, A.lock d u (R.input t)) ∨ ∀ p v, R.field t (A.ir + 1) p = some v → A.lock d v (R.input (t + 1)) := by
  have key : ∀ k, A.fitsAt d n k → (∀ p v, R.field t (A.ir + 1) p = some v → k ≤ slot d n (size (R.field t A.ir) (R.heard t A.ir p))) →
      ∀ p v, R.field t (A.ir + 1) p = some v → A.lock d v (R.input (t + 1)) := fun k f h p v e => by
    refine lock_of f (Nat.le_trans (h p v e) (slot_mono (count_mono fun q hq => ?_)))
    have s := R.step t A.ir p L.ir_lt; rw [e] at s
    rcases s with ⟨_, o, _⟩ | ⟨_, o, ho, _⟩
    · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hq; obtain ⟨a, w, b⟩ := hq
      have : w = v := o w ⟨q, a, b⟩
      simp [R.next, b, this]
    · simp [Rule.pick, L.no_mult] at ho
  rcases g.share with f | ⟨st, f⟩
  · refine Or.inr (key _ f fun p v e => ?_)
    have s := R.step t A.ir p L.ir_lt; rw [e] at s
    rcases s with ⟨_, _, k⟩ | ⟨_, o, ho, _⟩
    · exact ((one_ok hn).1 k).2
    · simp [Rule.pick, L.no_mult] at ho
  · rcases opening hn L al g.two (g.one 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) L.ir_lt)) (al t) st.1 with nb | ⟨_, _, u⟩
    · refine Or.inr (key _ f fun p v _ => ?_)
      have := some_on hn (al t) nb (Nat.le_of_lt L.ir_lt) st.2 A.ir L.ir_pos (Nat.le_refl _)
      rw [size_full this]; exact ((net_ok hn).1 (al t A.ir L.ir_lt)).1 p
    · exact Or.inl u

theorem back {t i v : Nat} : ∀ j, i ≤ j → j ≤ A.r → ∀ p, R.field t j p = some v → ∃ q, R.field t i q = some v := by
  intro j ij; induction ij with
  | refl => exact fun _ p h => ⟨p, h⟩
  | @step j _ ih =>
    intro l p h; have s := R.step t j p (by omega); rw [h] at s
    obtain ⟨q, _, e⟩ := gives_hears s; exact ih (by omega) q e

/-- A decision is the only one in its phase, and its value is safe from then on. -/
theorem decision {t v : Nat} {p : Fin n} (h : R.field t A.r p = some v) : only v (R.field t A.r) ∧ A.lock d v (R.input (t + 1)) := by
  rcases deciding_round hn L al g t with ⟨u, lu⟩ | dr
  · obtain ⟨o, l⟩ := lock_phase hn L al g.smor lu
    have o := o A.r (Nat.le_trans L.ir_pos (Nat.le_of_lt L.ir_lt)) (Nat.le_refl _)
    have : v = u := o p v h
    subst this; exact ⟨o, l⟩
  · obtain ⟨q, hq⟩ := back hn L al g A.r (Nat.succ_le_of_lt L.ir_lt) (Nat.le_refl _) p h
    have l := dr q v hq
    exact ⟨only_on (fun p' w e => lock_unique hn L al g (dr p' w e) l) A.r (Nat.succ_le_of_lt L.ir_lt) (Nat.le_refl _), l⟩
theorem agreement {t s v w : Nat} {p q : Fin n} (a : R.field t A.r p = some v) (b : R.field s A.r q = some w) : v = w := by
  have later : ∀ {t s v w : Nat} {p q : Fin n}, R.field t A.r p = some v → R.field s A.r q = some w → t < s → v = w := fun {t s v w p q} a b l => by
    have lk := lock_run hn L al g.smor (decision hn L al g a).2 s l
    exact ((lock_phase hn L al g.smor lk).1 A.r (Nat.le_trans L.ir_pos (Nat.le_of_lt L.ir_lt)) (Nat.le_refl _) q w b).symm
  rcases Nat.lt_trichotomy t s with l | l | l
  · exact later a b l
  · subst l; exact ((decision hn L al g a).1 q w b).symm
  · exact (later b a l).symm

/-! ### Termination -/
theorem lock_all {v : Nat} {i : Fin n → Nat} (h : ∀ p, i p = v) : A.lock d v i := by
  have z : others v i = 0 := count_zero.2 fun p => by simp [h p]
  have a := g.two; have b := g.one 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) L.ir_lt)
  refine ⟨fun c => ?_, fun s hs => ?_⟩
  · rw [z, slot_zero hn] at c; unfold Alg.one0 at c; omega
  · rw [z]; exact pos_of_slot (d := d) hn (by unfold Alg.two0 at hs; omega)

theorem unifies {w : Nat → Net} {t : Nat} (u : A.unifierAt d n w) (k : R.keeps w t) :
    (∃ v, A.lock d v (R.input t) ∧ (A.rule 0).two ≤ (A.rule 0).one) ∨ ∃ v, ∀ p, R.field t A.ir p = some v := by
  obtain ⟨o, e, e1, e2, e3, e4⟩ := u
  rcases opening hn L al g.two (g.one 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) L.ir_lt)) k o with nb | ⟨_, l, v, lv⟩
  · refine Or.inr ?_
    have ir := L.ir_lt
    have nb := some_on hn (m := e + 1) k nb (by omega) (fun j a b => e3 j a (by omega)) (e + 1) (by omega) (Nat.le_refl _)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (nb ⟨0, hn⟩)
    refine ⟨v, all_on hn k (i := e + 1) (fun p => ?_) (Nat.le_of_lt ir) (fun j a b => e4 j (by omega) b) A.ir (by omega) (Nat.le_refl _)⟩
    have a := R.step t e p (by omega); have b := R.step t e ⟨0, hn⟩ (by omega)
    rw [((net_ok hn).1 (k e (by omega))).2 e2 p ⟨0, hn⟩] at a
    rw [← hv]; exact gives_unique a b
  · exact Or.inl ⟨v, lv, by have := o.1; omega⟩

theorem decides_all {w : Nat → Net} {t v : Nat} (de : A.decider w) (k : R.keeps w t) (lk : A.lock d v (R.input t))
    (h : (A.rule 0).two ≤ (A.rule 0).one ∨ ∀ p, R.input t p = v) : ∀ p, R.field t A.r p = some v := by
  have r0 : 0 < A.r := Nat.lt_of_le_of_lt (Nat.zero_le _) L.ir_lt
  have so := de 0 r0
  rcases h with h | h
  · have nb : ∀ p, R.field t 1 p ≠ none := by
      rcases opening hn L al g.two (g.one 0 r0) k ⟨Nat.le_trans h so.2, Or.inl so.2⟩ with nb | ⟨_, l, _⟩
      · exact nb
      · exact absurd so.2 (by omega)
    have o := (lock_phase hn L al g.smor lk).1 1 (Nat.le_refl _) r0
    refine all_on hn k (i := 1) (fun p => ?_) (Nat.le_refl _) (fun j _ b => de j b) A.r r0 (Nat.le_refl _)
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (nb p); rw [hz, o p z hz]
  · exact all_on hn k (i := 0) (fun p => by rw [R.start, h p]) (Nat.le_refl _) (fun j _ b => de j b) A.r (Nat.zero_le _) (Nat.le_refl _)

/-- **A good algorithm solves consensus**, and no machine even writes a second, different decision. -/
theorem GoodAt_solves (gap : Nat) (fa : R.fair gap) : (∀ p q v w, R.decides p v → R.decides q w → v = w) ∧ ∀ p, ∃ v, R.decides p v := by
  refine ⟨fun p q v w ⟨t, a, _⟩ ⟨s, b, _⟩ => agreement hn L al g a b, ?_⟩
  obtain ⟨_, τ, sp, ord⟩ := fa
  obtain ⟨i, j, ij, jk, un, de⟩ := g.live
  have mono : ∀ j, i ≤ j → j < A.k → τ i ≤ τ j := by
    intro j ij; induction ij with
    | refl => exact fun _ => Nat.le_refl _
    | @step j _ ih => exact fun l => by have := ih (by omega); have := ord j l; show τ i ≤ τ (j + 1); omega
  have kj := sp j jk
  have fin : ∃ v, ∀ p, R.field (τ j) A.r p = some v := by
    rcases unifies hn L al g un (sp i (by omega)) with ⟨v, lk, h⟩ | ⟨v, h⟩
    · exact ⟨v, decides_all hn L al g de kj (lock_run hn L al g.smor lk _ (mono j ij jk)) (Or.inl h)⟩
    · rcases Nat.lt_or_ge (τ i) (τ j) with l | l
      · have all : ∀ p, R.input (τ i + 1) p = v := fun p => by rw [R.next, h p]; rfl
        have keep : ∀ s, τ i + 1 ≤ s → ∀ p, R.input s p = v := fun s hs => by
          induction hs with
          | refl => exact all
          | @step s _ ih =>
            intro p; rw [R.next]; cases e : R.field s A.ir p with
            | none => exact ih p
            | some w =>
              obtain ⟨q, hq⟩ := back hn L al g A.ir (Nat.zero_le _) (Nat.le_of_lt L.ir_lt) p e
              rw [R.start, ih q] at hq; exact (Option.some.inj hq).symm
        exact ⟨v, decides_all hn L al g de kj (lock_all hn L al g (keep _ l)) (Or.inr (keep _ l))⟩
      · have e : τ i = τ j := Nat.le_antisymm (mono j ij jk) l
        rw [e] at h
        exact ⟨v, all_on hn kj h (Nat.le_refl _) (fun j _ b => de j b) A.r (Nat.le_of_lt L.ir_lt) (Nat.le_refl _)⟩
  obtain ⟨v, h⟩ := fin
  intro p
  obtain ⟨t, ht, m⟩ := least_num (P := fun t => R.field t A.r p ≠ none) ⟨τ j, by show R.field (τ j) A.r p ≠ none; rw [h p]; simp⟩
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 ht
  refine ⟨w, t, hw, fun s l => Classical.byContradiction fun c => ?_⟩
  have := m s c; omega
end

theorem solves_of_goodAt (hn : 0 < n) (L : Legal d A) (g : A.GoodAt d n) (gap : Nat) : Solves gap d n A := fun _ f => GoodAt_solves hn L f.1 g gap f
/-- **Sufficient for every number of machines.** -/
theorem solves_of_good (L : Legal d A) (g : A.good d) (gap : Nat) (hn : 0 < n) : Solves gap d n A := solves_of_goodAt hn L (g.at hn) gap
end Wide
