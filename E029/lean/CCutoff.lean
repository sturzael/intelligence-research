import CJoint
/-! Whole runs of randomised algorithms, and the theorem for the full language. Inputs have no timestamps here, so the state between phases is just the inputs. -/
namespace Machines
variable {n d : Nat} {A : Algorithm} {t k : Nat}

/-- Phase `t` can turn the inputs `a` into `a'` while `c` is decided. -/
def Moves (d n : Nat) (A : Algorithm) (t : Nat) (a : Fin n → Bool) (c : Fin n → Vote) (a' : Fin n → Bool) : Prop :=
  ∃ (l : Fin n) (i : Fin n → Vote) (flip : Fin n → Bool), (A.phase t).run d n l (heard (full a)) i c ∧ (∀ p, a' p = (i p).getD (if (A.phase t).updates then flip p else a p)) ∧ (A.lucky t = true → ∀ p, flip p = A.bit d n i)
/-- `d` small machines have the input `w`. -/
def Most (b : Fin (d + 1) → Bool) (w : Bool) : Prop := d ≤ num (full b) (some w)
/-- The toss of phase `t` is lucky, but nobody can write a new input. So everybody gets the same bit, in small and large systems. -/
def Resets (A : Algorithm) (t : Nat) : Prop := A.lucky t = true ∧ (A.phase t).updates = true ∧ ¬ (A.phase t).Live true false
/-- The bit that everybody gets then. -/
def Algorithm.reset (A : Algorithm) : Bool := A.toss 0 0
/-- In phase `t` somebody may decide. -/
def Algorithm.Speaks (A : Algorithm) (t : Nat) : Prop := (A.phase t).Live false false

/-! ### One phase -/

theorem Moves.of_run {l : Fin n} {a : Fin n → Bool} {i c : Fin n → Vote} (r : (A.phase t).run d n l (heard (full a)) i c) : ∃ a', Moves d n A t a c a' :=
  ⟨_, l, i, fun _ => A.bit d n i, r, fun _ => rfl, fun _ _ => rfl⟩
/-- The coins do not matter to somebody who writes an input. -/
theorem Moves.written {l : Fin n} {a : Fin n → Bool} {i c : Fin n → Vote} (r : (A.phase t).run d n l (heard (full a)) i c) :
    ∃ a', Moves d n A t a c a' ∧ ∀ w, num i (some w) ≤ num (full a') (some w) :=
  ⟨_, ⟨l, i, fun _ => A.bit d n i, r, fun _ => rfl, fun _ _ => rfl⟩, fun w => count_mono fun p hp => by simp [full, beq_iff_eq.1 hp]⟩
theorem move_total (fA : (A.phase t).fits d false true) (hn : 0 < n) (a : Fin n → Bool) : ∃ c a', Moves d n A t a c a' := by
  obtain ⟨i, c, r⟩ := stage_total (l := ⟨0, hn⟩) fA hn (heard (full a)); exact ⟨c, Moves.of_run r⟩
/-- Where nobody can decide, nobody does. -/
theorem Moves.silent {a a' : Fin n → Bool} {c : Fin n → Vote} (big : d ≤ n ∨ (A.phase t).light false) (m : Moves d n A t a c a') (h : ¬ A.Speaks t) : c = fun _ => none := by
  obtain ⟨l, i, -, r, -⟩ := m; exact ends_dead big h ((A.phase t).sides r).2
/-- What a reset does. -/
theorem Moves.reset (hn : 0 < n) {a a' : Fin n → Bool} {c : Fin n → Vote} (big : d ≤ n ∨ (A.phase t).light false) (m : Moves d n A t a c a') (h : Resets A t) : a' = fun _ => A.reset := by
  obtain ⟨l, i, flip, r, e, lucky⟩ := m
  obtain rfl := ends_dead big h.2.2 ((A.phase t).sides r).1
  funext p
  rw [e p, if_pos h.2.1, lucky h.1 p]
  have : ∀ v, count (fun p : Fin n => (none : Vote) == some v) = 0 := fun v => count_zero.2 fun _ => rfl
  simp only [Option.getD, Algorithm.bit, this, level_eq, slot_zero hn, Algorithm.reset]

theorem Most.mostly {b : Fin (d + 1) → Bool} {w : Bool} (h : Most b w) : Mostly d false b (fun _ => 0) w := by
  refine ⟨fun j => full b j == some w, h, count_congr fun j => ?_, count_zero.2 fun j => ?_⟩
  · by_cases e : b j = w <;> simp [full, e]
  · by_cases e : b j = w <;> simp [full, e]
/-- From inputs that are mostly `w` a phase can leave them so, unless it is a reset. -/
theorem move_calm (hd : 0 < d) (fA : (A.phase t).fits d false true) {b : Fin (d + 1) → Bool} {w : Bool} (h : Most b w) (nr : ¬ Resets A t) : ∃ c b', Moves d (d + 1) A t b c b' ∧ Most b' w := by
  by_cases live : (A.phase t).Live true false
  · obtain ⟨P, e, lP⟩ := live
    obtain ⟨l', r'⟩ := P.sends_inputs hd ((A.phase t).fits_side true fA e) lP h.mostly
    obtain ⟨c', r'⟩ := (A.phase t).extend_in (l := l') fA (Nat.succ_pos d) (by rw [e]; exact r')
    obtain ⟨b', m, le⟩ := Moves.written r'
    exact ⟨c', b', m, Nat.le_trans (by rw [num_const]; omega) (le w)⟩
  · obtain ⟨i, c, r⟩ := stage_total (l := 0) fA (Nat.succ_pos d) (heard (full b))
    obtain rfl := ends_dead (.inl (Nat.le_succ d)) live ((A.phase t).sides r).1
    by_cases u : (A.phase t).updates = true
    · exact ⟨c, b, ⟨0, _, b, r, fun p => by simp, fun lucky => absurd ⟨lucky, u, live⟩ nr⟩, h⟩
    · exact ⟨c, b, ⟨0, _, _, r, fun p => by rw [if_neg u]; rfl, fun _ _ => rfl⟩, h⟩
theorem move_sends (hd : 0 < d) (fA : (A.phase t).fits d false true) {b : Fin (d + 1) → Bool} {w : Bool} (h : Most b w) (sp : A.Speaks t) : ∃ b', Moves d (d + 1) A t b (fun _ => some w) b' := by
  obtain ⟨l', i', r⟩ := stage_sends hd fA h.mostly sp; exact Moves.of_run r

/-- The small system is trapped: both values are decided at once, or `w` is decided and most new inputs are `!w`. -/
def Caught (c' : Fin (d + 1) → Vote) (b' : Fin (d + 1) → Bool) : Prop := Mixed c' ∨ ∃ w, (∃ j, c' j = some w) ∧ Most b' (!w)
section
variable {a a' : Fin n → Bool} {b : Fin (d + 1) → Bool} {c : Fin n → Vote} {p : Fin n} {u : Vote}
theorem fits_rep (fit : Fits (full a) (full b)) : Rep d false a (fun _ => 0) b fun _ => 0 := by simpa [Rep] using fit

/-- **One phase.** The small system keeps up with the inputs while somebody ends with `u` too, or it is trapped. -/
theorem move_follows (hd : 0 < d) (hn : 0 < n) (fA : (A.phase t).fits d false true) (chain : ∀ G H, G ∈ (A.phase t).guards → H ∈ (A.phase t).guards → G.le H ∨ H.le G) (big : d ≤ n ∨ (A.phase t).light false)
    (fit : Fits (full a) (full b)) (m : Moves d n A t a c a') (hp : c p = u) : ∃ c' b', Moves d (d + 1) A t b c' b' ∧ ((Fits (full a') (full b') ∧ Hits c' u) ∨ Caught c' b') := by
  obtain ⟨l, i, flip, r, e, lucky⟩ := m
  have caught : ∀ {i' c' : Fin (d + 1) → Vote} {b' : Fin (d + 1) → Bool}, Kept.Trap i' c' → (∀ w, num i' (some w) ≤ num (full b') (some w)) → Caught c' b' := fun h le => h.imp_right fun ⟨w, h1, h2⟩ => ⟨w, h1, Nat.le_trans h2 (le _)⟩
  have le : ∀ (x' : Fin (d + 1) → Bool) (i' : Fin (d + 1) → Vote) w, num i' (some w) ≤ num (full (next x' i')) (some w) := fun x' i' w => count_mono fun p hp => by simp [full, next, beq_iff_eq.1 hp]
  by_cases up : (A.phase t).updates = true
  case neg =>
    -- No input is updated, and no coin is tossed.
    obtain rfl : a' = next a i := funext fun p => by rw [e p, if_neg up]; rfl
    obtain ⟨l', i', c', r', h⟩ := Kept.stage_follows hd hn fA chain big (fits_rep fit) (keeps_keeper (t := 0) hd hn (fits_rep fit) (fun _ => Nat.le_refl 0) fun _ => Nat.le_refl 0) r hp
    refine ⟨c', next b i', ⟨l', i', fun _ => A.bit d (d + 1) i', r', fun p => by rw [if_neg up]; rfl, fun _ _ => rfl⟩, h.imp (.imp_left fun k => ?_) fun h => caught h (le _ _)⟩
    simpa [Keeps, Rep] using k
  by_cases lk : A.lucky t = true
  · -- A lucky toss.
    obtain rfl : a' = next (fun _ => A.bit d n i) i := funext fun p => by rw [e p, if_pos up, lucky lk]; rfl
    obtain ⟨l', i', c', r', h⟩ := Kept.stage_follows hd hn fA chain big (fits_rep fit) (tossed_keeper hd hn A.toss) r hp
    exact ⟨c', next (fun _ => A.bit d (d + 1) i') i', ⟨l', i', fun _ => A.bit d (d + 1) i', r', fun p => by rw [if_pos up]; rfl, fun _ _ => rfl⟩, h.imp_right fun h => caught h (le _ _)⟩
  · -- Free coins. The new inputs are what they would be if the old ones had been `a'` and were kept.
    have same : next a' i = a' := funext fun p => by unfold next; rw [e p]; cases i p <;> rfl
    obtain ⟨b₀, fit', -⟩ := exists_fit hd hn a' true
    obtain ⟨l', i', c', r', h⟩ := Kept.stage_follows hd hn fA chain big (fits_rep fit) (keeps_keeper (t := 0) hd hn (fits_rep fit') (fun _ => Nat.le_refl 0) fun _ => Nat.le_refl 0) r hp
    refine ⟨c', next b₀ i', ⟨l', i', b₀, r', fun p => by rw [if_pos up]; rfl, fun h => absurd h lk⟩, h.imp (.imp_left fun k => ?_) fun h => caught h (le _ _)⟩
    have k : Fits (full (next a' i)) (full (next b₀ i')) := by simpa [Keeps, Rep] using k
    rwa [same] at k
theorem move_both (hd : 0 < d) (hn : 0 < n) (fA : (A.phase t).fits d false true) (big : d ≤ n ∨ (A.phase t).light false) (fit : Fits (full a) (full b)) (m : Moves d n A t a c a') (h : Mixed c) :
    ∃ c' b', Moves d (d + 1) A t b c' b' ∧ Mixed c' := by
  obtain ⟨l, i, -, r, -⟩ := m
  obtain ⟨l', i', c', r', h⟩ := stage_both hd hn fA big (fits_rep fit) r h
  obtain ⟨b', m⟩ := Moves.of_run r'; exact ⟨c', b', m, h⟩
theorem move_hits (hd : 0 < d) (hn : 0 < n) (fA : (A.phase t).fits d false true) (big : d ≤ n ∨ (A.phase t).light false) (fit : Fits (full a) (full b)) (m : Moves d n A t a c a') (hp : c p = u) :
    ∃ c' b', Moves d (d + 1) A t b c' b' ∧ c' 0 = u := by
  obtain ⟨l, i, -, r, -⟩ := m
  obtain ⟨l', i', c', r', h⟩ := stage_hits hd hn fA big (fits_rep fit) r hp
  obtain ⟨b', m⟩ := Moves.of_run r'; exact ⟨c', b', m, h⟩
end

/-! ### Runs -/

/-- From phase `k` on, the algorithm can be run from the inputs `a` so that the decisions of phase `t` are `D t`. -/
def Runs (d n : Nat) (A : Algorithm) (k : Nat) (a : Fin n → Bool) (D : Nat → Fin n → Vote) : Prop := ∃ input : Nat → Fin n → Bool, input k = a ∧ ∀ t, k ≤ t → Moves d n A t (input t) (D t) (input (t + 1))

theorem CoinRun.moves (st : A.stamped = false) (co : A.coins = true) (r : CoinRun d n A) (t : Nat) : Moves d n A t (r.input t) (r.decide t) (r.input (t + 1)) := by
  obtain ⟨i, h, e, lucky⟩ := r.step t
  rw [st] at h; exact ⟨_, i, r.flip t, h, fun p => by simpa [co] using (e p).1, lucky⟩
theorem Runs.run (st : A.stamped = false) (co : A.coins = true) {a : Fin n → Bool} {D : Nat → Fin n → Vote} (h : Runs d n A 0 a D) : ∃ r : CoinRun d n A, r.decide = D ∧ r.input 0 = a := by
  obtain ⟨input, h0, h⟩ := h
  have h := fun t => h t (Nat.zero_le t)
  obtain ⟨lead, h⟩ := Classical.skolem.1 h
  obtain ⟨i, h⟩ := Classical.skolem.1 h
  obtain ⟨flip, h⟩ := Classical.skolem.1 h
  let time : Nat → Fin n → Nat := Nat.rec (fun _ => 0) fun t τ p => if i t p = none then τ p else t + 1
  exact ⟨⟨input, time, lead, flip, D, fun _ => rfl, fun t => ⟨i t, by rw [st]; exact (h t).1, fun p => ⟨by rw [co, Bool.true_and]; exact (h t).2.1 p, rfl⟩, (h t).2.2⟩⟩, rfl, h0⟩

/-- **A run can be built one phase at a time.** `I t a` is what we know about the inputs before phase `t`, and `E t c` what we want of its decisions. -/
theorem Runs.build {k : Nat} {I : Nat → (Fin n → Bool) → Prop} {E : Nat → (Fin n → Vote) → Prop} {a : Fin n → Bool} (start : I k a)
    (step : ∀ t a, k ≤ t → I t a → ∃ c a', Moves d n A t a c a' ∧ I (t + 1) a' ∧ E t c) : ∃ D, Runs d n A k a D ∧ ∀ t, k ≤ t → E t (D t) := by
  have step : ∀ (t : Nat) (a : Fin n → Bool), ∃ (c : Fin n → Vote) (a' : Fin n → Bool), k ≤ t → I t a → Moves d n A t a c a' ∧ I (t + 1) a' ∧ E t c := fun t a => by
    by_cases h : k ≤ t ∧ I t a
    · obtain ⟨c, a', h⟩ := step t a h.1 h.2; exact ⟨c, a', fun _ _ => h⟩
    · exact ⟨fun _ => none, a, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  simp only [Classical.skolem] at step
  obtain ⟨c, go, h⟩ := step
  let state : Nat → Fin n → Bool := Nat.rec a fun t s => if t < k then a else go t s
  have before : ∀ t, t ≤ k → state t = a := fun t => by
    cases t with
    | zero => exact fun _ => rfl
    | succ t => exact fun h => if_pos h
  have after : ∀ t, k ≤ t → state (t + 1) = go t (state t) := fun t h => if_neg (Nat.not_lt.2 h)
  have inv : ∀ t, I (k + t) (state (k + t)) := fun t => by
    induction t with
    | zero => rw [Nat.add_zero, before k (Nat.le_refl k)]; exact start
    | succ t ih => rw [← Nat.add_assoc, after _ (Nat.le_add_right k t)]; exact (h _ _ (Nat.le_add_right k t) ih).2.1
  have inv : ∀ t, k ≤ t → I t (state t) := fun t ht => by have := inv (t - k); rwa [Nat.add_sub_cancel' ht] at this
  exact ⟨fun t => c t (state t), ⟨state, before k (Nat.le_refl k), fun t ht => by rw [after t ht]; exact (h t _ ht (inv t ht)).1⟩, fun t ht => (h t _ ht (inv t ht)).2.2⟩
/-- One phase, and then a run of the later ones. -/
theorem Runs.cons {a a' : Fin n → Bool} {c : Fin n → Vote} {D : Nat → Fin n → Vote} (m : Moves d n A k a c a') (h : Runs d n A (k + 1) a' D) : Runs d n A k a fun t => if t = k then c else D t := by
  obtain ⟨input, h1, h⟩ := h
  refine ⟨fun t => if t = k then a else input t, if_pos rfl, fun t ht => ?_⟩
  by_cases e : t = k
  · subst e; simpa [h1] using m
  · have := h t (by omega)
    simpa [e, show t + 1 ≠ k by omega] using this
theorem runs_total (legal : LedLegal d false A.phase) (hn : 0 < n) (k : Nat) (a : Fin n → Bool) : ∃ D, Runs d n A k a D := by
  obtain ⟨D, h, -⟩ := Runs.build (A := A) (d := d) (k := k) (a := a) (I := fun _ _ => True) (E := fun _ _ => True) trivial fun t a _ _ => by
    obtain ⟨c, a', m⟩ := move_total (legal.1 t) hn a; exact ⟨c, a', m, trivial, trivial⟩
  exact ⟨D, h⟩

/-- From any inputs in phase `k` one can go on as after the reset in a later phase `s`. -/
theorem through_reset (legal : LedLegal d false A.phase) {s : Nat} (rs : Resets A s) {D : Nat → Fin (d + 1) → Vote} (h : Runs d (d + 1) A (s + 1) (fun _ => A.reset) D) :
    ∀ m k (b : Fin (d + 1) → Bool), k + m = s → ∃ D', Runs d (d + 1) A k b D' ∧ ∀ t, s < t → D' t = D t
  | 0, k, b, e => by
    obtain rfl : k = s := by omega
    obtain ⟨c, b', m⟩ := move_total (legal.1 k) (Nat.succ_pos d) b
    obtain rfl := m.reset (Nat.succ_pos d) (.inl (Nat.le_succ d)) rs
    exact ⟨_, h.cons m, fun t ht => if_neg (by omega)⟩
  | m + 1, k, b, e => by
    obtain ⟨c, b', mv⟩ := move_total (legal.1 k) (Nat.succ_pos d) b
    obtain ⟨D', h', e'⟩ := through_reset legal rs h m (k + 1) b' (by omega)
    exact ⟨_, h'.cons mv, fun t ht => by rw [← e' t ht]; exact if_neg (by omega)⟩

/-- **After a trap.** The inputs are mostly `w`, and somebody may decide in phase `T`. Then `w` can be decided, unless a reset comes before anybody may decide. -/
theorem most_runs (hd : 0 < d) (legal : LedLegal d false A.phase) {T : Nat} (sp : A.Speaks T) :
    ∀ m k (b : Fin (d + 1) → Bool) w, k + m = T → Most b w → (∃ D, Runs d (d + 1) A k b D ∧ ∃ t p, k ≤ t ∧ D t p = some w) ∨ ∃ s, k ≤ s ∧ s < T ∧ Resets A s ∧ ∀ j, k ≤ j → j ≤ s → ¬ A.Speaks j
  | m, k, b, w, e, h => by
    by_cases now : A.Speaks k
    · obtain ⟨b', mv⟩ := move_sends hd (legal.1 k) h now
      obtain ⟨D, g⟩ := runs_total legal (Nat.succ_pos d) (k + 1) b'
      exact .inl ⟨_, g.cons mv, k, 0, Nat.le_refl k, if_pos rfl ▸ by simp⟩
    have lt : k < T := Nat.lt_of_le_of_ne (by omega) fun e => now (e ▸ sp)
    by_cases rs : Resets A k
    · exact .inr ⟨k, Nat.le_refl k, lt, rs, fun j h1 h2 => by rwa [Nat.le_antisymm h2 h1]⟩
    obtain ⟨c, b', mv, h'⟩ := move_calm hd (legal.1 k) h rs
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases most_runs hd legal sp m (k + 1) b' w (by omega) h' with ⟨D, g, t, p, ht, hp⟩ | ⟨s, h1, h2, rs, quiet⟩
    · exact .inl ⟨_, g.cons mv, t, p, by omega, by simpa [show t ≠ k by omega] using hp⟩
    · exact .inr ⟨s, by omega, h2, rs, fun j h3 h4 => if e : j = k then e ▸ now else quiet j (by omega) h4⟩

/-! ### Following a large run -/

/-- From here both values can be decided. -/
def CanBoth (d : Nat) (A : Algorithm) (k : Nat) (b : Fin (d + 1) → Bool) : Prop := ∃ D, Runs d (d + 1) A k b D ∧ ∀ v, ∃ t p, k ≤ t ∧ D t p = some v
/-- From here `v` can be decided. -/
def CanOne (d : Nat) (A : Algorithm) (k : Nat) (b : Fin (d + 1) → Bool) (v : Bool) : Prop := ∃ D, Runs d (d + 1) A k b D ∧ ∃ t p, k ≤ t ∧ D t p = some v
/-- From here machine 0 can wait for ever. -/
def CanWait (d : Nat) (A : Algorithm) (k : Nat) (b : Fin (d + 1) → Bool) : Prop := ∃ D, Runs d (d + 1) A k b D ∧ ∀ t, k ≤ t → D t 0 = none

section
variable {b b' : Fin (d + 1) → Bool} {c : Fin (d + 1) → Vote} {v w : Bool}
theorem CanOne.now (legal : LedLegal d false A.phase) (m : Moves d (d + 1) A k b c b') (h : ∃ p, c p = some v) : CanOne d A k b v := by
  obtain ⟨D, g⟩ := runs_total legal (Nat.succ_pos d) (k + 1) b'; obtain ⟨p, h⟩ := h; exact ⟨_, g.cons m, k, p, Nat.le_refl k, by simpa using h⟩
theorem CanOne.later (m : Moves d (d + 1) A k b c b') (h : CanOne d A (k + 1) b' v) : CanOne d A k b v := by
  obtain ⟨D, g, t, p, ht, h⟩ := h; exact ⟨_, g.cons m, t, p, by omega, by simpa [show t ≠ k by omega] using h⟩
theorem CanOne.reset (legal : LedLegal d false A.phase) {s : Nat} (rs : Resets A s) (ks : k ≤ s) (h : CanOne d A (s + 1) (fun _ => A.reset) v) (b : Fin (d + 1) → Bool) : CanOne d A k b v := by
  obtain ⟨D, g, t, p, ht, h⟩ := h; obtain ⟨D', g', e⟩ := through_reset legal rs g (s - k) k b (by omega); exact ⟨D', g', t, p, by omega, by rw [e t (by omega)]; exact h⟩
theorem CanBoth.reset (legal : LedLegal d false A.phase) {s : Nat} (rs : Resets A s) (ks : k ≤ s) (h : CanBoth d A (s + 1) fun _ => A.reset) (b : Fin (d + 1) → Bool) : CanBoth d A k b := by
  obtain ⟨D, g, h⟩ := h; obtain ⟨D', g', e⟩ := through_reset legal rs g (s - k) k b (by omega)
  exact ⟨D', g', fun v => by obtain ⟨t, p, ht, h⟩ := h v; exact ⟨t, p, by omega, by rw [e t (by omega)]; exact h⟩⟩
theorem CanBoth.later (m : Moves d (d + 1) A k b c b') (h : CanBoth d A (k + 1) b') : CanBoth d A k b := by
  obtain ⟨D, g, h⟩ := h; exact ⟨_, g.cons m, fun v => by obtain ⟨t, p, ht, h⟩ := h v; exact ⟨t, p, by omega, by simpa [show t ≠ k by omega] using h⟩⟩
theorem CanBoth.now (legal : LedLegal d false A.phase) (m : Moves d (d + 1) A k b c b') (h : Mixed c) : CanBoth d A k b := by
  obtain ⟨D, g⟩ := runs_total legal (Nat.succ_pos d) (k + 1) b'
  exact ⟨_, g.cons m, fun v => by obtain ⟨p, h⟩ := h v; exact ⟨k, p, Nat.le_refl k, by simpa using h⟩⟩
/-- `w` now and the other value later. -/
theorem CanBoth.join (m : Moves d (d + 1) A k b c b') (h : ∃ p, c p = some w) (h' : CanOne d A (k + 1) b' (!w)) : CanBoth d A k b := by
  obtain ⟨D, g, t, q, ht, hq⟩ := h'; obtain ⟨p, hp⟩ := h
  exact ⟨_, g.cons m, (Bool.forall_bool' w).2 ⟨⟨k, p, Nat.le_refl k, by simpa using hp⟩, t, q, by omega, by simpa [show t ≠ k by omega] using hq⟩⟩
theorem CanBoth.one (h : CanBoth d A k b) (v : Bool) : CanOne d A k b v := by obtain ⟨D, g, h⟩ := h; exact ⟨D, g, h v⟩
/-- A trapped system can decide both values, unless a reset comes before anybody may decide. -/
theorem Caught.both (hd : 0 < d) (legal : LedLegal d false A.phase) (m : Moves d (d + 1) A k b c b') (h : Caught c b') {T : Nat} (hT : k < T) (sp : A.Speaks T) :
    CanBoth d A k b ∨ ∃ s, k < s ∧ s < T ∧ Resets A s ∧ ∀ j, k < j → j ≤ s → ¬ A.Speaks j := by
  rcases h with h | ⟨w, h, most⟩
  · exact .inl (.now legal m h)
  · exact (most_runs hd legal sp (T - (k + 1)) (k + 1) b' (!w) (by omega) most).imp_left (.join m h)
end
theorem fits_const (hn : 0 < n) (v : Bool) : Fits (full fun _ : Fin n => v) (full fun _ : Fin (d + 1) => v) := fits_of hn fun q => by
  have : ∀ m, num (full fun _ : Fin m => v) (some v) = m := fun m => num_const (some v)
  show slot d n (num _ (some v)) ≤ num _ (some v); rw [this, this]; exact Nat.le_succ_of_le (slot_le hn (Nat.le_refl n))

section
variable (hd : 0 < d) (hn : 0 < n) (legal : LedLegal d false A.phase) (big : d ≤ n ∨ ∀ t, (A.phase t).light false)
  {input : Nat → Fin n → Bool} {D : Nat → Fin n → Vote} (r : ∀ t, Moves d n A t (input t) (D t) (input (t + 1)))
include big r

/-- Where the large system decides, somebody may decide. -/
theorem speaks_of {t : Nat} {p : Fin n} {v : Bool} (h : D t p = some v) : A.Speaks t :=
  Classical.byContradiction fun no => by have := (r t).silent (big.imp_right (· t)) no; rw [this] at h; cases h
include hn
/-- After a reset the inputs are represented again. -/
theorem fits_reset {s : Nat} (rs : Resets A s) : Fits (full (input (s + 1))) (full fun _ : Fin (d + 1) => A.reset) := by
  rw [(r s).reset hn (big.imp_right (· s)) rs]; exact fits_const hn _

include hd legal

/-- If the large system decides `v` in phase `T`, so can the small one, from any phase before on. -/
theorem one_too {T : Nat} {p : Fin n} {v : Bool} (hp : D T p = some v) (k : Nat) (b : Fin (d + 1) → Bool) (le : k ≤ T) (fit : Fits (full (input k)) (full b)) : CanOne d A k b v := by
  by_cases e : k = T
  · subst e
    obtain ⟨c', b', m, h⟩ := move_hits hd hn (legal.1 k) (big.imp_right (· k)) fit (r k) hp
    exact .now legal m ⟨0, h⟩
  obtain ⟨c', b', m, ⟨fit', -⟩ | tr⟩ := move_follows hd hn (legal.1 k) (legal.2 k k) (big.imp_right (· k)) fit (r k) (p := p) rfl
  · exact .later m (one_too hp (k + 1) b' (by omega) fit')
  · rcases tr.both hd legal m (T := T) (by omega) (speaks_of big r hp) with h | ⟨s, h1, h2, rs, -⟩
    · exact h.one v
    · exact .reset legal rs (by omega) (one_too hp (s + 1) _ (by omega) (fits_reset hn big r rs)) b
termination_by T - k
/-- If the large system decides `v` in phase `T` and `!v` then or later, the small one can decide both from any phase before on. -/
theorem both_too {T U : Nat} {p q : Fin n} {v : Bool} (TU : T ≤ U) (hp : D T p = some v) (hq : D U q = some (!v)) (k : Nat) (b : Fin (d + 1) → Bool) (le : k ≤ T) (fit : Fits (full (input k)) (full b)) :
    CanBoth d A k b := by
  by_cases e : k = T
  · subst e
    by_cases same : k = U
    · subst same
      obtain ⟨c', b', m, h⟩ := move_both hd hn (legal.1 k) (big.imp_right (· k)) fit (r k) ((Bool.forall_bool' v).2 ⟨⟨p, hp⟩, q, hq⟩)
      exact .now legal m h
    obtain ⟨c', b', m, ⟨fit', j, hj, -⟩ | tr⟩ := move_follows hd hn (legal.1 k) (legal.2 k k) (big.imp_right (· k)) fit (r k) hp
    · exact .join m ⟨j, hj⟩ (one_too hd hn legal big r hq (k + 1) b' (by omega) fit')
    · rcases tr.both hd legal m (T := U) (by omega) (speaks_of big r hq) with h | ⟨s, h1, h2, rs, -⟩
      · exact h
      · -- The reset makes up for everything. So just decide `v` now.
        obtain ⟨c', b', m, h⟩ := move_hits hd hn (legal.1 k) (big.imp_right (· k)) fit (r k) hp
        exact .join m ⟨0, h⟩ (.reset legal rs (by omega) (one_too hd hn legal big r hq (s + 1) _ (by omega) (fits_reset hn big r rs)) b')
  obtain ⟨c', b', m, ⟨fit', -⟩ | tr⟩ := move_follows hd hn (legal.1 k) (legal.2 k k) (big.imp_right (· k)) fit (r k) (p := p) rfl
  · exact .later m (both_too TU hp hq (k + 1) b' (by omega) fit')
  · rcases tr.both hd legal m (T := T) (by omega) (speaks_of big r hp) with h | ⟨s, h1, h2, rs, -⟩
    · exact h
    · exact .reset legal rs (by omega) (both_too TU hp hq (s + 1) _ (by omega) (fits_reset hn big r rs)) b
termination_by T - k

/-- If a large machine waits for ever, a small one can, or two can decide differently. -/
theorem wait_too {p : Fin n} (hp : ∀ t, D t p = none) (b : Fin (d + 1) → Bool) (fit : Fits (full (input 0)) (full b)) : CanWait d A 0 b ∨ CanBoth d A 0 b := Classical.byContradiction fun f => by
  -- While it cannot fail, the small system keeps up, or it waits for a reset and nobody may decide before that.
  have keep : ∀ {k b c' b'}, ¬ (CanWait d A k b ∨ CanBoth d A k b) → Moves d (d + 1) A k b c' b' → c' 0 = none → ¬ (CanWait d A (k + 1) b' ∨ CanBoth d A (k + 1) b') := fun {k b c' b'} f m c0 h => by
    refine f (h.imp (fun ⟨D, g, w⟩ => ⟨_, g.cons m, fun t ht => ?_⟩) (.later m))
    by_cases e : t = k
    · simp [e, c0]
    · simpa [e] using w t (by omega)
  obtain ⟨D', g, wait⟩ := Runs.build (A := A) (d := d) (k := 0) (I := fun k b => ¬ (CanWait d A k b ∨ CanBoth d A k b) ∧ (Fits (full (input k)) (full b) ∨ ∃ s, k ≤ s ∧ Resets A s ∧ ∀ j, k ≤ j → j ≤ s → ¬ A.Speaks j))
    (E := fun _ c => c 0 = none) ⟨f, .inl fit⟩ fun k b _ ⟨f, h⟩ => by
      rcases h with fit | ⟨s, h1, rs, quiet⟩
      · obtain ⟨c', b', m, ⟨fit', j, hj, j0⟩ | tr⟩ := move_follows hd hn (legal.1 k) (legal.2 k k) (big.imp_right (· k)) fit (r k) (hp k)
        · have c0 : c' 0 = none := j0 rfl ▸ hj
          exact ⟨c', b', m, ⟨keep f m c0, .inl fit'⟩, c0⟩
        · obtain ⟨c₀, b₀, m₀, c0⟩ := move_hits hd hn (legal.1 k) (big.imp_right (· k)) fit (r k) (hp k)
          by_cases later : ∃ T, k < T ∧ A.Speaks T
          · obtain ⟨T, hT, sp⟩ := later
            rcases tr.both hd legal m hT sp with h | ⟨s, h1, -, rs, quiet⟩
            · exact absurd (.inr h) f
            · exact ⟨c₀, b₀, m₀, ⟨keep f m₀ c0, .inr ⟨s, h1, rs, fun j h => quiet j h⟩⟩, c0⟩
          · -- Nobody ever decides later. So let machine 0 stay undecided now.
            obtain ⟨D, g⟩ := runs_total legal (Nat.succ_pos d) (k + 1) b₀
            refine absurd (.inl ⟨D, g, fun t ht => ?_⟩) (keep f m₀ c0)
            obtain ⟨input, -, g⟩ := g
            rw [(g t ht).silent (.inl (Nat.le_succ d)) fun sp => later ⟨t, by omega, sp⟩]
      · obtain ⟨c', b', m⟩ := move_total (legal.1 k) (Nat.succ_pos d) b
        have c0 : c' 0 = none := by rw [m.silent (.inl (Nat.le_succ d)) (quiet k (Nat.le_refl k) h1)]
        refine ⟨c', b', m, ⟨keep f m c0, ?_⟩, c0⟩
        by_cases e : k = s
        · subst e; rw [m.reset (Nat.succ_pos d) (.inl (Nat.le_succ d)) rs]; exact .inl (fits_reset hn big r rs)
        · exact .inr ⟨s, by omega, rs, fun j h => quiet j (by omega)⟩
  exact f (.inl ⟨D', g, wait⟩)
end

/-! ### The theorem -/

theorem CanBoth.disagrees (st : A.stamped = false) (co : A.coins = true) {b : Fin (d + 1) → Bool} (h : CanBoth d A 0 b) : CoinDisagrees d (d + 1) A := by
  obtain ⟨D, g, h⟩ := h; obtain ⟨r, rfl, -⟩ := g.run st co
  obtain ⟨t, p, -, h0⟩ := h false; obtain ⟨s, q, -, h1⟩ := h true
  exact ⟨r, t, p, s, q, h0, h1⟩

/-- There are runs from all inputs, so the three properties are never true just because nothing can happen. -/
theorem coin_run_exists (legal : CoinLegal d A) (hn : 0 < n) (a : Fin n → Bool) : ∃ r : CoinRun d n A, r.input 0 = a := by
  cases co : A.coins with
  | false =>
    obtain ⟨D, input, time, h1, h0, h⟩ := goes_total legal.1 hn 0 a fun _ => 0
    have h := fun t => h t (Nat.zero_le t)
    obtain ⟨lead, h⟩ := Classical.skolem.1 h
    obtain ⟨r, -, e⟩ := LedRun.coin co ⟨input, time, lead, D, fun p => by rw [h0], fun t => by
      obtain ⟨i, r, e1, e2⟩ := h t; exact ⟨i, r, fun p => ⟨by rw [e1]; rfl, by rw [e2]; rfl⟩⟩⟩
    exact ⟨r, e ▸ h1⟩
  | true =>
    have st : A.stamped = false := Bool.eq_false_iff.2 fun st => legal.2 ⟨st, co⟩
    obtain ⟨D, g⟩ := runs_total (st ▸ legal.1 : LedLegal d false A.phase) hn 0 a
    obtain ⟨r, -, e⟩ := g.run st co; exact ⟨r, e⟩

/-- If two machines can ever decide differently with `n` machines, then they can with `d + 1`. -/
theorem coin_agreement_cutoff (hd : 0 < d) (legal : CoinLegal d A) (hn : 0 < n) (big : d ≤ n ∨ ∀ t, (A.phase t).light false) (h : CoinDisagrees d n A) : CoinDisagrees d (d + 1) A := by
  cases co : A.coins with
  | false =>
    obtain ⟨r, b⟩ := h; obtain ⟨r, e, -⟩ := r.led co
    obtain ⟨r, b⟩ := led_agreement_cutoff hd legal.1 hn big ⟨r, e ▸ b⟩; obtain ⟨r, e, -⟩ := r.coin co; exact ⟨r, e ▸ b⟩
  | true =>
    have st : A.stamped = false := Bool.eq_false_iff.2 fun st => legal.2 ⟨st, co⟩
    have legal : LedLegal d false A.phase := st ▸ legal.1
    obtain ⟨r, t, p, s, q, hp, hq⟩ := h
    obtain ⟨b, fit, -⟩ := exists_fit hd hn (r.input 0) true
    rcases Nat.le_total t s with le | le
    · exact (both_too hd hn legal big (r.moves st co) le hp hq 0 b (Nat.zero_le _) fit).disagrees st co
    · exact (both_too hd hn legal big (r.moves st co) le hq hp 0 b (Nat.zero_le _) fit).disagrees st co
/-- If some machine can wait for ever with `n` machines, then with `d + 1` some machine can wait for ever or two can decide differently. -/
theorem coin_waiting_cutoff (hd : 0 < d) (legal : CoinLegal d A) (hn : 0 < n) (big : d ≤ n ∨ ∀ t, (A.phase t).light false) (h : CoinHangs d n A) : CoinHangs d (d + 1) A ∨ CoinDisagrees d (d + 1) A := by
  cases co : A.coins with
  | false =>
    obtain ⟨r, b⟩ := h; obtain ⟨r, e, -⟩ := r.led co
    exact (led_waiting_cutoff hd legal.1 hn big ⟨r, e ▸ b⟩).imp (fun ⟨r, b⟩ => by obtain ⟨r, e, -⟩ := r.coin co; exact ⟨r, e ▸ b⟩) fun ⟨r, b⟩ => by obtain ⟨r, e, -⟩ := r.coin co; exact ⟨r, e ▸ b⟩
  | true =>
    have st : A.stamped = false := Bool.eq_false_iff.2 fun st => legal.2 ⟨st, co⟩
    have legal : LedLegal d false A.phase := st ▸ legal.1
    obtain ⟨r, p, hp⟩ := h
    obtain ⟨b, fit, -⟩ := exists_fit hd hn (r.input 0) true
    refine (wait_too hd hn legal big (r.moves st co) hp b fit).imp (fun ⟨D, g, w⟩ => ?_) fun h => CanBoth.disagrees st co h
    obtain ⟨r', rfl, -⟩ := g.run st co; exact ⟨r', 0, fun t => w t (Nat.zero_le t)⟩
/-- If a value that was nobody's input can be decided with `n` machines, then also with `d + 1`. -/
theorem coin_validity_cutoff (hd : 0 < d) (legal : CoinLegal d A) (hn : 0 < n) (big : d ≤ n ∨ ∀ t, (A.phase t).light false) (h : CoinInvents d n A) : CoinInvents d (d + 1) A := by
  obtain ⟨r, t, p, v, hp, no⟩ := h
  cases co : A.coins with
  | false =>
    obtain ⟨r', e1, e2⟩ := r.led co
    obtain ⟨q, hq⟩ := led_decision_was_input r' (by rw [e1]; exact hp); exact absurd (by rw [← e2]; exact hq) (no q)
  | true =>
    have st : A.stamped = false := Bool.eq_false_iff.2 fun st => legal.2 ⟨st, co⟩
    have legal : LedLegal d false A.phase := st ▸ legal.1
    -- All inputs are `!v`, in the small system too.
    have all : r.input 0 = fun _ => !v := funext fun q => by have := no q; revert this; cases r.input 0 q <;> cases v <;> simp
    obtain ⟨D, g, s, q, -, hq⟩ := one_too hd hn legal big (r.moves st co) hp 0 (fun _ => !v) (Nat.zero_le _) (by rw [all]; exact fits_const hn _)
    obtain ⟨r', rfl, e⟩ := g.run st co
    exact ⟨r', s, q, v, hq, fun q => by rw [e]; cases v <;> simp⟩

/-- **Checking `d + 1` machines is enough for the full language**: leaders, and timestamps or coins. If with `d + 1` machines no two decisions ever differ, everybody always decides, and only inputs are decided, then the same is true with `n`. -/
theorem coin_cutoff (hd : 0 < d) (legal : CoinLegal d A) (h : CoinSolves d (d + 1) A) (n : Nat) (hn : 0 < n)
    (big : d ≤ n ∨ ∀ t, (A.phase t).light false) : CoinSolves d n A :=
  ⟨fun b => h.1 (coin_agreement_cutoff hd legal hn big b), fun b => (coin_waiting_cutoff hd legal hn big b).elim h.2.1 h.1, fun b => h.2.2 (coin_validity_cutoff hd legal hn big b)⟩
end Machines
