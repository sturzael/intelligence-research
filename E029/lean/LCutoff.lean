import LJoint
/-! Whole runs, and the theorem for the language with leaders and timestamps. -/
namespace Machines
variable {n d : Nat} {stamped : Bool} {A : Nat → Stage}

/-- From phase `k` on, the algorithm can be run from the inputs `a` with the times `τ` so that the decisions of phase `t` are `D t`. -/
def Goes (d n : Nat) (stamped : Bool) (A : Nat → Stage) (k : Nat) (a : Fin n → Bool) (τ : Fin n → Nat) (D : Nat → Fin n → Vote) : Prop :=
  ∃ (input : Nat → Fin n → Bool) (time : Nat → Fin n → Nat), input k = a ∧ time k = τ ∧
    ∀ t, k ≤ t → ∃ l i, (A t).run d n l (inputs stamped (input t) (time t)) i (D t) ∧ input (t + 1) = next (input t) i ∧ time (t + 1) = stamp t (time t) i

/-- From the start this is a run. -/
theorem Goes.run {a : Fin n → Bool} {D : Nat → Fin n → Vote} (h : Goes d n stamped A 0 a (fun _ => 0) D) : ∃ r : LedRun d n stamped A, r.decide = D := by
  obtain ⟨input, time, -, h0, h⟩ := h
  have h := fun t => h t (Nat.zero_le t)
  obtain ⟨lead, h⟩ := Classical.skolem.1 h
  exact ⟨⟨input, time, lead, D, fun p => by rw [h0], fun t => by
    obtain ⟨i, r, e1, e2⟩ := h t; exact ⟨i, r, fun p => ⟨by rw [e1]; rfl, by rw [e2]; rfl⟩⟩⟩, rfl⟩
/-- **A run can be built one phase at a time.** `I t a τ` is what we know about the inputs before phase `t`, and `E t c` what we want of its decisions. -/
theorem Goes.build {k : Nat} {I : Nat → (Fin n → Bool) → (Fin n → Nat) → Prop} {E : Nat → (Fin n → Vote) → Prop} {a : Fin n → Bool} {τ : Fin n → Nat} (start : I k a τ)
    (step : ∀ t a τ, k ≤ t → I t a τ → ∃ l i c, (A t).run d n l (inputs stamped a τ) i c ∧ I (t + 1) (next a i) (stamp t τ i) ∧ E t c) :
    ∃ D, Goes d n stamped A k a τ D ∧ ∀ t, k ≤ t → E t (D t) := by
  have step : ∀ (t : Nat) (s : (Fin n → Bool) × (Fin n → Nat)), ∃ (i c : Fin n → Vote), k ≤ t → I t s.1 s.2 →
      (∃ l, (A t).run d n l (inputs stamped s.1 s.2) i c) ∧ I (t + 1) (next s.1 i) (stamp t s.2 i) ∧ E t c := fun t s => by
    by_cases h : k ≤ t ∧ I t s.1 s.2
    · obtain ⟨l, i, c, r, h⟩ := step t s.1 s.2 h.1 h.2; exact ⟨i, c, fun _ _ => ⟨⟨l, r⟩, h⟩⟩
    · exact ⟨fun _ => none, fun _ => none, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  simp only [Classical.skolem] at step
  obtain ⟨i, c, h⟩ := step
  let state : Nat → (Fin n → Bool) × (Fin n → Nat) := Nat.rec (a, τ) fun t s => if t < k then (a, τ) else (next s.1 (i t s), stamp t s.2 (i t s))
  have before : ∀ t, t ≤ k → state t = (a, τ) := fun t => by
    cases t with
    | zero => exact fun _ => rfl
    | succ t => exact fun h => if_pos h
  have after : ∀ t, k ≤ t → state (t + 1) = (next (state t).1 (i t (state t)), stamp t (state t).2 (i t (state t))) := fun t h => if_neg (Nat.not_lt.2 h)
  have inv : ∀ t, I (k + t) (state (k + t)).1 (state (k + t)).2 := fun t => by
    induction t with
    | zero => rw [Nat.add_zero, before k (Nat.le_refl k)]; exact start
    | succ t ih => rw [← Nat.add_assoc, after _ (Nat.le_add_right k t)]; exact (h _ _ (Nat.le_add_right k t) ih).2.1
  have inv : ∀ t, k ≤ t → I t (state t).1 (state t).2 := fun t ht => by have := inv (t - k); rwa [Nat.add_sub_cancel' ht] at this
  refine ⟨fun t => c t (state t), ⟨fun t => (state t).1, fun t => (state t).2, congrArg Prod.fst (before k (Nat.le_refl k)), congrArg Prod.snd (before k (Nat.le_refl k)), fun t ht => ?_⟩, fun t ht => (h t _ ht (inv t ht)).2.2⟩
  obtain ⟨l, r⟩ := (h t _ ht (inv t ht)).1
  exact ⟨l, _, r, congrArg Prod.fst (after t ht), congrArg Prod.snd (after t ht)⟩
/-- One phase, and then a run of the later ones. -/
theorem Goes.cons {k : Nat} {a : Fin n → Bool} {τ : Fin n → Nat} {l : Fin n} {i c : Fin n → Vote} {D : Nat → Fin n → Vote} (r : (A k).run d n l (inputs stamped a τ) i c)
    (h : Goes d n stamped A (k + 1) (next a i) (stamp k τ i) D) : Goes d n stamped A k a τ fun t => if t = k then c else D t := by
  obtain ⟨input, time, h1, h2, h⟩ := h
  refine ⟨fun t => if t = k then a else input t, fun t => if t = k then τ else time t, if_pos rfl, if_pos rfl, fun t ht => ?_⟩
  by_cases e : t = k
  · subst e; refine ⟨l, i, ?_, ?_, ?_⟩ <;> simp [h1, h2, r]
  · have := h t (by omega)
    simpa [e, show t + 1 ≠ k by omega] using this

/-- Times stay in the past. -/
theorem stamp_old {t : Nat} {τ : Fin n → Nat} (old : ∀ p, τ p ≤ t) (i : Fin n → Vote) (p : Fin n) : stamp t τ i p ≤ t + 1 := by
  unfold stamp; split
  · exact Nat.le_succ_of_le (old p)
  · exact Nat.le_refl _
/-- The phases from `k` on can always be run. -/
theorem goes_total (legal : LedLegal d stamped A) (hn : 0 < n) (k : Nat) (a : Fin n → Bool) (τ : Fin n → Nat) : ∃ D, Goes d n stamped A k a τ D := by
  obtain ⟨D, h, -⟩ := Goes.build (A := A) (d := d) (stamped := stamped) (k := k) (a := a) (τ := τ) (I := fun _ _ _ => True) (E := fun _ _ => True) trivial fun t a τ _ _ => by
    obtain ⟨i, c, r⟩ := stage_total (l := ⟨0, hn⟩) (legal.1 t) hn (inputs stamped a τ); exact ⟨_, i, c, r, trivial, trivial⟩
  exact ⟨D, h⟩
/-- In phase `t` somebody may decide. -/
def Speaks (A : Nat → Stage) (t : Nat) : Prop := (A t).Live false false

variable {k : Nat} {a : Fin (d + 1) → Bool} {τ : Fin (d + 1) → Nat}

/-- From inputs that are mostly `w`, the small system can decide `w` if somebody may ever decide. -/
theorem goes_mostly (hd : 0 < d) (legal : LedLegal d stamped A) (old : ∀ j, τ j ≤ k) {w : Bool} (h : Mostly d stamped a τ w) {T : Nat} (hT : k ≤ T) (live : Speaks A T) :
    ∃ D, Goes d (d + 1) stamped A k a τ D ∧ ∃ t p, k ≤ t ∧ D t p = some w := by
  obtain ⟨D, g, e⟩ := Goes.build (A := A) (d := d) (stamped := stamped) (k := k) (a := a) (τ := τ) (I := fun t a τ => (∀ j, τ j ≤ t) ∧ (t ≤ T → Mostly d stamped a τ w)) (E := fun t c => t = T → c 0 = some w) ⟨old, fun _ => h⟩
    fun t a τ _ ⟨old, h⟩ => by
      rcases Nat.lt_trichotomy t T with lt | rfl | gt
      · obtain ⟨l', i', c', r, m⟩ := stage_calm hd (legal.1 t) old (h (Nat.le_of_lt lt))
        exact ⟨l', i', c', r, ⟨stamp_old old i', fun _ => m⟩, fun e => absurd e (Nat.ne_of_lt lt)⟩
      · obtain ⟨l', i', r⟩ := stage_sends hd (legal.1 t) (h (Nat.le_refl t)) live
        exact ⟨l', i', _, r, ⟨stamp_old old i', fun h => absurd h (Nat.not_succ_le_self t)⟩, fun _ => rfl⟩
      · obtain ⟨i, c, r⟩ := stage_total (l := (0 : Fin (d + 1))) (legal.1 t) (Nat.succ_pos d) (inputs stamped a τ)
        exact ⟨_, i, c, r, ⟨stamp_old old i, fun h => by omega⟩, fun e => by omega⟩
  exact ⟨D, g, T, 0, hT, e T hT rfl⟩

/-- From here both values can be decided. -/
def Both (d : Nat) (stamped : Bool) (A : Nat → Stage) (k : Nat) (a : Fin (d + 1) → Bool) (τ : Fin (d + 1) → Nat) : Prop := ∃ D, Goes d (d + 1) stamped A k a τ D ∧ ∀ v, ∃ t p, k ≤ t ∧ D t p = some v
/-- From here machine 0 can wait for ever. -/
def Waits (d : Nat) (stamped : Bool) (A : Nat → Stage) (k : Nat) (a : Fin (d + 1) → Bool) (τ : Fin (d + 1) → Nat) : Prop := ∃ D, Goes d (d + 1) stamped A k a τ D ∧ ∀ t, k ≤ t → D t 0 = none

theorem Both.cons {l : Fin (d + 1)} {i c : Fin (d + 1) → Vote} (r : (A k).run d (d + 1) l (inputs stamped a τ) i c) {D : Nat → Fin (d + 1) → Vote}
    (g : Goes d (d + 1) stamped A (k + 1) (next a i) (stamp k τ i) D) (h : ∀ v, (∃ p, c p = some v) ∨ ∃ t p, k + 1 ≤ t ∧ D t p = some v) : Both d stamped A k a τ :=
  ⟨_, g.cons r, fun v => (h v).elim (fun ⟨p, h⟩ => ⟨k, p, Nat.le_refl k, by simpa using h⟩) fun ⟨t, p, ht, h⟩ => ⟨t, p, by omega, by simpa [show t ≠ k by omega] using h⟩⟩
/-- From a trap both values can be decided, if somebody may ever decide later. -/
theorem trap_both (hd : 0 < d) (legal : LedLegal d stamped A) (old : ∀ j, τ j ≤ k) {l : Fin (d + 1)} {i c : Fin (d + 1) → Vote} (r : (A k).run d (d + 1) l (inputs stamped a τ) i c) (h : Trap d stamped k a τ i c)
    {T : Nat} (hT : k < T) (live : Speaks A T) : Both d stamped A k a τ := by
  rcases h with m | ⟨u, hu, m⟩
  · obtain ⟨D, g⟩ := goes_total legal (Nat.succ_pos d) (k + 1) (next a i) (stamp k τ i); exact .cons r g fun v => .inl (m v)
  · obtain ⟨D, g, h⟩ := goes_mostly hd legal (stamp_old old i) m hT live
    exact .cons r g ((Bool.forall_bool' u).2 ⟨.inl hu, .inr h⟩)

/-- Where the large system decides, somebody may decide. -/
theorem speaks (big : d ≤ n ∨ ∀ t, (A t).light false) {t : Nat} {l : Fin n} {X : Sent n} {i c : Fin n → Vote} (r : (A t).run d n l X i c) {p : Fin n} {v : Bool} (hp : c p = some v) : Speaks A t :=
  Classical.byContradiction fun h => by obtain rfl := ends_dead (big.imp_right (· t)) h ((A t).sides r).2; cases hp

/-- A step of a large run, in terms of `next` and `stamp`. -/
theorem LedRun.step' (r : LedRun d n stamped A) (t : Nat) : ∃ i, (A t).run d n (r.leader t) (inputs stamped (r.input t) (r.time t)) i (r.decide t) ∧ r.input (t + 1) = next (r.input t) i ∧ r.time (t + 1) = stamp t (r.time t) i := by
  obtain ⟨i, h, e⟩ := r.step t; exact ⟨i, h, funext fun p => (e p).1, funext fun p => (e p).2⟩
theorem LedRun.old (r : LedRun d n stamped A) (t : Nat) : ∀ p, r.time t p ≤ t := by
  induction t with
  | zero => exact fun p => Nat.le_of_eq (r.start p)
  | succ t ih => obtain ⟨i, -, -, e⟩ := r.step' t; rw [e]; exact stamp_old ih i

/-- If the large system decides `v` in phase `T`, so can the small one, from any phase before on. -/
theorem decides_too (hd : 0 < d) (hn : 0 < n) (legal : LedLegal d stamped A) (big : d ≤ n ∨ ∀ t, (A t).light false) (r : LedRun d n stamped A) {T : Nat} {p : Fin n} {v : Bool} (hp : r.decide T p = some v) :
    ∀ m k (a : Fin (d + 1) → Bool) τ, k + m = T → (∀ j, τ j ≤ k) → Rep d stamped (r.input k) (r.time k) a τ → ∃ D, Goes d (d + 1) stamped A k a τ D ∧ ∃ t p, k ≤ t ∧ D t p = some v
  | 0, k, a, τ, e, old, rep => by
    obtain rfl : k = T := by omega
    obtain ⟨i, h, -⟩ := r.step' k
    obtain ⟨l', i', c', r', h'⟩ := stage_hits hd hn (legal.1 k) (big.imp_right (· k)) rep h hp
    obtain ⟨D, g⟩ := goes_total legal (Nat.succ_pos d) (k + 1) (next a i') (stamp k τ i')
    exact ⟨_, g.cons r', k, 0, Nat.le_refl k, by simpa using h'⟩
  | m + 1, k, a, τ, e, old, rep => by
    obtain ⟨i, h, e1, e2⟩ := r.step' k
    obtain ⟨j, hj, -, -⟩ := r.step' T
    obtain ⟨l', i', c', r', ⟨kp, -⟩ | tr⟩ := stage_follows hd hn (legal.1 k) (legal.2 k k) (big.imp_right (· k)) rep (r.old k) old h (p := p) rfl
    · obtain ⟨D, g, t, q, ht, hq⟩ := decides_too hd hn legal big r hp m (k + 1) (next a i') (stamp k τ i') (by omega) (stamp_old old i') (by rw [e1, e2]; exact kp)
      exact ⟨_, g.cons r', t, q, by omega, by simpa [show t ≠ k by omega] using hq⟩
    · obtain ⟨D, g, h⟩ := trap_both hd legal old r' tr (T := T) (by omega) (speaks big hj hp); exact ⟨D, g, h v⟩
/-- If the large system decides `v` in phase `T` and `!v` then or later, the small one can decide both from any phase before on. -/
theorem decides_both (hd : 0 < d) (hn : 0 < n) (legal : LedLegal d stamped A) (big : d ≤ n ∨ ∀ t, (A t).light false) (r : LedRun d n stamped A) {T U : Nat} (le : T ≤ U) {p q : Fin n} {v : Bool}
    (hp : r.decide T p = some v) (hq : r.decide U q = some (!v)) :
    ∀ m k (a : Fin (d + 1) → Bool) τ, k + m = T → (∀ j, τ j ≤ k) → Rep d stamped (r.input k) (r.time k) a τ → Both d stamped A k a τ
  | 0, k, a, τ, e, old, rep => by
    obtain rfl : k = T := by omega
    obtain ⟨i, h, e1, e2⟩ := r.step' k
    by_cases same : k = U
    · subst same
      obtain ⟨l', i', c', r', m⟩ := stage_both hd hn (legal.1 k) (big.imp_right (· k)) rep h ((Bool.forall_bool' v).2 ⟨⟨p, hp⟩, q, hq⟩)
      obtain ⟨D, g⟩ := goes_total legal (Nat.succ_pos d) (k + 1) (next a i') (stamp k τ i')
      exact .cons r' g fun v => .inl (m v)
    obtain ⟨j, hj, -, -⟩ := r.step' U
    obtain ⟨l', i', c', r', ⟨kp, j, hj, -⟩ | tr⟩ := stage_follows hd hn (legal.1 k) (legal.2 k k) (big.imp_right (· k)) rep (r.old k) old h hp
    · obtain ⟨D, g, h⟩ := decides_too hd hn legal big r hq (U - (k + 1)) (k + 1) (next a i') (stamp k τ i') (by omega) (stamp_old old i') (by rw [e1, e2]; exact kp)
      exact .cons r' g ((Bool.forall_bool' v).2 ⟨.inl ⟨j, hj⟩, .inr h⟩)
    · exact trap_both hd legal old r' tr (T := U) (by omega) (speaks big hj hq)
  | m + 1, k, a, τ, e, old, rep => by
    obtain ⟨i, h, e1, e2⟩ := r.step' k
    obtain ⟨j, hj, -, -⟩ := r.step' T
    obtain ⟨l', i', c', r', ⟨kp, -⟩ | tr⟩ := stage_follows hd hn (legal.1 k) (legal.2 k k) (big.imp_right (· k)) rep (r.old k) old h (p := p) rfl
    · obtain ⟨D, g, h⟩ := decides_both hd hn legal big r le hp hq m (k + 1) (next a i') (stamp k τ i') (by omega) (stamp_old old i') (by rw [e1, e2]; exact kp)
      exact .cons r' g fun v => .inr (h v)
    · exact trap_both hd legal old r' tr (T := T) (by omega) (speaks big hj hp)

/-- If both values can be decided from the start, two machines can decide differently. -/
theorem Both.disagrees (h : Both d stamped A 0 a fun _ => 0) : LedDisagrees d (d + 1) stamped A := by
  obtain ⟨D, g, h⟩ := h; obtain ⟨r, rfl⟩ := g.run
  obtain ⟨t, p, -, h0⟩ := h false; obtain ⟨s, q, -, h1⟩ := h true
  exact ⟨r, t, p, s, q, h0, h1⟩

/-- If two machines can ever decide differently with `n` machines, then they can with `d + 1`. -/
theorem led_agreement_cutoff (hd : 0 < d) (legal : LedLegal d stamped A) (hn : 0 < n) (big : d ≤ n ∨ ∀ t, (A t).light false) (h : LedDisagrees d n stamped A) : LedDisagrees d (d + 1) stamped A := by
  obtain ⟨r, t, p, s, q, hp, hq⟩ := h
  obtain ⟨x', rep⟩ := rep_start (stamped := stamped) hd hn (r.input 0)
  have rep : Rep d stamped (r.input 0) (r.time 0) x' fun _ => 0 := by rw [show r.time 0 = fun _ => 0 from funext r.start]; exact rep
  rcases Nat.le_total t s with le | le
  · exact (decides_both hd hn legal big r le hp hq t 0 x' _ (by omega) (fun _ => Nat.le_refl 0) rep).disagrees
  · exact (decides_both hd hn legal big r le hq hp s 0 x' _ (by omega) (fun _ => Nat.le_refl 0) rep).disagrees

/-- If some machine can wait for ever with `n` machines, then with `d + 1` some machine can wait for ever or two can decide differently. -/
theorem led_waiting_cutoff (hd : 0 < d) (legal : LedLegal d stamped A) (hn : 0 < n) (big : d ≤ n ∨ ∀ t, (A t).light false) (h : LedHangs d n stamped A) :
    LedHangs d (d + 1) stamped A ∨ LedDisagrees d (d + 1) stamped A := by
  obtain ⟨r, p, hp⟩ := h
  obtain ⟨x', rep⟩ := rep_start (stamped := stamped) hd hn (r.input 0)
  have rep : Rep d stamped (r.input 0) (r.time 0) x' fun _ => 0 := by rw [show r.time 0 = fun _ => 0 from funext r.start]; exact rep
  have bad : Waits d stamped A 0 x' (fun _ => 0) ∨ Both d stamped A 0 x' fun _ => 0 := Classical.byContradiction fun f => by
    -- If it cannot fail, it keeps up for ever, and then machine 0 waits for ever.
    obtain ⟨D, g, wait⟩ := Goes.build (A := A) (d := d) (stamped := stamped) (k := 0) (I := fun k a τ => Rep d stamped (r.input k) (r.time k) a τ ∧ (∀ j, τ j ≤ k) ∧ ¬ (Waits d stamped A k a τ ∨ Both d stamped A k a τ))
      (E := fun _ c => c 0 = none) ⟨rep, fun _ => Nat.le_refl 0, f⟩ fun k a τ _ ⟨rep, old, f⟩ => by
        obtain ⟨i, h, e1, e2⟩ := r.step' k
        obtain ⟨l', i', c', r', ⟨kp, j, hj, j0⟩ | tr⟩ := stage_follows hd hn (legal.1 k) (legal.2 k k) (big.imp_right (· k)) rep (r.old k) old h (hp k)
        · have c0 : c' 0 = none := j0 rfl ▸ hj
          refine ⟨l', i', c', r', ⟨by rw [e1, e2]; exact kp, stamp_old old i', fun h => f (h.imp (fun ⟨D, g, w⟩ => ⟨_, g.cons r', fun t ht => ?_⟩) fun ⟨D, g, b⟩ => .cons r' g fun v => .inr (b v))⟩, c0⟩
          by_cases e : t = k
          · simp [e, c0]
          · simpa [e] using w t (by omega)
        · refine absurd ?_ f
          by_cases later : ∃ T, k < T ∧ Speaks A T
          · obtain ⟨T, hT, live⟩ := later; exact .inr (trap_both hd legal old r' tr hT live)
          · -- Nobody ever decides later. So let machine 0 stay undecided now.
            obtain ⟨l', i', c', r', c0⟩ := stage_hits hd hn (legal.1 k) (big.imp_right (· k)) rep h (hp k)
            obtain ⟨D, g⟩ := goes_total legal (Nat.succ_pos d) (k + 1) (next a i') (stamp k τ i')
            refine .inl ⟨_, g.cons r', fun t ht => ?_⟩
            by_cases e : t = k
            · simp [e, c0]
            · obtain ⟨input, time, -, -, g⟩ := g
              obtain ⟨l, i, h, -⟩ := g t (by omega)
              have := ends_dead (.inl (Nat.le_succ d)) (fun live => later ⟨t, by omega, live⟩) ((A t).sides h).2
              simp [e, this]
    exact f (.inl ⟨D, g, wait⟩)
  refine bad.imp (fun ⟨D, g, h⟩ => ?_) Both.disagrees
  obtain ⟨r, rfl⟩ := g.run; exact ⟨r, 0, fun t => h t (Nat.zero_le t)⟩

/-- **Checking `d + 1` machines is enough, also with leaders and timestamps.** -/
theorem led_cutoff (hd : 0 < d) (legal : LedLegal d stamped A) (h : LedSolves d (d + 1) stamped A) (n : Nat) (hn : 0 < n)
    (big : d ≤ n ∨ ∀ t, (A t).light false) : LedSolves d n stamped A :=
  ⟨fun b => h.1 (led_agreement_cutoff hd legal hn big b), fun b => (led_waiting_cutoff hd legal hn big b).elim h.2 h.1⟩
end Machines
