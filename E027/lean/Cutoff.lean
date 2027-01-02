import Phases
/-! Whole runs, and the theorems. -/
namespace Machines
variable {n d : Nat} {A : Nat → Phase}

/-- **A run can be built one phase at a time.** `I k a` is what we know about the inputs `a` of phase `k`, and `D k c` what we want of its decisions `c`. -/
theorem Run.build {I : Nat → (Fin n → Bool) → Prop} {D : Nat → (Fin n → Vote) → Prop} {a : Fin n → Bool} (start : I 0 a)
    (step : ∀ k a, I k a → ∃ i c, (A k).run d n (full a) i c ∧ I (k + 1) (next a i) ∧ D k c) : ∃ r : Run d n A, r.input 0 = a ∧ ∀ k, D k (r.decide k) := by
  simp only [Classical.skolem] at step
  obtain ⟨i, c, h⟩ := step
  let input : ∀ k, { a // I k a } := Nat.rec ⟨a, start⟩ fun k a => ⟨next a.1 (i k a.1 a.2), (h k a.1 a.2).2.1⟩
  exact ⟨⟨fun k => (input k).1, fun k => c k _ (input k).2, fun k => ⟨_, (h k _ (input k).2).1, fun _ => rfl⟩⟩, rfl, fun k => (h k _ (input k).2).2.2⟩
/-- The phases from `k` on can be run from any inputs, and if these are all `v`, nothing but `v` is ever decided. -/
theorem Run.total (legal : Legal d A) (hn : 0 < n) (k : Nat) (a : Fin n → Bool) :
    ∃ r : Run d n fun t => A (t + k), r.input 0 = a ∧ ∀ t v, (a = fun _ => v) → ∀ p, r.decide t p = some v ∨ r.decide t p = none :=
  Run.build (I := fun _ b => ∀ v, (a = fun _ => v) → b = fun _ => v) (D := fun _ c => ∀ v, (a = fun _ => v) → ∀ p, c p = some v ∨ c p = none) (fun _ h => h) fun t b hb => by
    obtain ⟨i, c, r⟩ := (A (t + k)).total (legal.1 _) hn (full b)
    refine ⟨i, c, r, fun v h => funext fun p => ?_, fun v h p => ?_⟩ <;> cases hb v h
    · rcases (Phase.valid _ r p).1 with h | h <;> simp [next, h]
    · exact (Phase.valid _ r p).2

/-- If two machines can ever decide differently, with any number of machines, then they can with `d + 1`. -/
theorem agreement_cutoff (hd : 0 < d) (legal : Legal d A) (hn : 0 < n) (h : Disagrees d n A) : Disagrees d (d + 1) A := by
  obtain ⟨r, t, p, s, q, hp, hq⟩ := h
  obtain ⟨x', fit, -⟩ := exists_fit hd hn (r.input 0) true
  -- Keep up with the large run until both decisions are made, then run on anyhow.
  obtain ⟨r', -, h⟩ := Run.build (A := A) (I := fun k a => t < k ∧ s < k ∨ Fits (full (r.input k)) (full a))
    (D := fun k c => (k = t → ∃ j, c j = some false) ∧ (k = s → ∃ j, c j = some true)) (.inr fit) fun k a hk => by
      obtain ⟨i, ri, e⟩ := r.step k
      have e : r.input (k + 1) = next (r.input k) i := funext e
      rcases hk with late | fit
      · obtain ⟨i', c', r'⟩ := (A k).total (legal.1 k) d.succ_pos (full a)
        exact ⟨i', c', r', .inl (by omega), by omega, by omega⟩
      by_cases kt : k = t <;> by_cases ks : k = s
      · obtain ⟨i', c', r', m⟩ := phase_both hd hn (legal.1 k) (legal.2 k k) fit ri fun | false => ⟨p, kt ▸ hp⟩ | true => ⟨q, ks ▸ hq⟩
        exact ⟨i', c', r', .inl (by omega), fun _ => m false, fun _ => m true⟩
      · obtain ⟨i', c', r', fit', m⟩ := phase_wants hd hn (legal.1 k) (legal.2 k k) fit ri (kt ▸ hp)
        exact ⟨i', c', r', .inr (e ▸ fit'), fun _ => m, (absurd · ks)⟩
      · obtain ⟨i', c', r', fit', m⟩ := phase_wants hd hn (legal.1 k) (legal.2 k k) fit ri (ks ▸ hq)
        exact ⟨i', c', r', .inr (e ▸ fit'), (absurd · kt), fun _ => m⟩
      · obtain ⟨i', c', r', fit'⟩ := phase_inputs hd hn (legal.1 k) (legal.2 k k) fit ri
        exact ⟨i', c', r', .inr (e ▸ fit'), (absurd · kt), (absurd · ks)⟩
  obtain ⟨j, hj⟩ := (h t).1 rfl; obtain ⟨l, hl⟩ := (h s).2 rfl
  exact ⟨r', t, j, s, l, hj, hl⟩

/-- From the inputs `a` at phase `k`, machine 0 can wait for ever or both values can be decided. -/
def Fails (d : Nat) (A : Nat → Phase) (k : Nat) (a : Fin (d + 1) → Bool) : Prop :=
  ∃ r : Run d (d + 1) fun t => A (t + k), r.input 0 = a ∧ ((∀ t, r.decide t 0 = none) ∨ ∀ v, ∃ t p, r.decide t p = some v)
/-- To fail from phase `k` on, it is enough that this phase and a run of the later ones do it together. -/
theorem Fails.cons {k : Nat} {a : Fin (d + 1) → Bool} {i c : Fin (d + 1) → Vote} (h : (A k).run d (d + 1) (full a) i c) (r : Run d (d + 1) fun t => A (t + (k + 1))) (hr : r.input 0 = next a i)
    (f : (c 0 = none ∧ ∀ t, r.decide t 0 = none) ∨ ∀ v, (∃ p, c p = some v) ∨ ∃ t p, r.decide t p = some v) : Fails d A k a := by
  refine ⟨⟨fun | 0 => a | t + 1 => r.input t, fun | 0 => c | t + 1 => r.decide t, fun | 0 => ⟨i, ?_, fun p => ?_⟩ | t + 1 => ?_⟩, rfl, f.imp ?_ ?_⟩
  · simpa using h
  · simp [hr, next]
  · simpa [Nat.add_right_comm t 1 k] using r.step t
  · exact fun ⟨h0, h⟩ => fun | 0 => h0 | t + 1 => h t
  · exact fun h v => (h v).elim (fun ⟨p, h⟩ => ⟨0, p, h⟩) fun ⟨t, p, h⟩ => ⟨t + 1, p, h⟩
/-- If a large machine stays undecided in phase `k`, the small system can fail from there, or it can keep up with machine 0 undecided. -/
theorem fails_or_follows (hd : 0 < d) (legal : Legal d A) (hn : 0 < n) {k : Nat} {x : Fin n → Bool} {a : Fin (d + 1) → Bool} (fit : Fits (full x) (full a)) {i c : Fin n → Vote}
    (r : (A k).run d n (full x) i c) {p : Fin n} (hp : c p = none) : Fails d A k a ∨ ∃ i' c', (A k).run d (d + 1) (full a) i' c' ∧ Fits (full (next x i)) (full (next a i')) ∧ c' 0 = none := by
  rcases phase_stays hd hn (legal.1 k) (legal.2 k k) fit r hp with keep | ⟨i', c', h, m⟩ | ⟨v, ⟨i₁, c₁, h₁, all₁, j, hj⟩, i₂, c₂, h₂, all₂, h0⟩
  · exact .inr keep
  · obtain ⟨r', hr, -⟩ := Run.total legal d.succ_pos (k + 1) (next a i')
    exact .inl (.cons h r' hr (.inr fun v => .inl (m v)))
  · -- The trap. Take one run of the later phases from inputs that are all `v`. If it decides anything, that is `v`: then let phase `k` decide `!v`. Otherwise let machine 0 stay undecided in phase `k`.
    obtain ⟨r', hr, only⟩ := Run.total legal d.succ_pos (k + 1) fun _ => v
    by_cases dec : ∃ t p, r'.decide t p = some v
    · refine .inl (.cons h₁ r' (hr.trans (funext all₁).symm) (.inr fun u => ?_))
      by_cases hu : u = v
      · exact .inr (hu ▸ dec)
      · exact .inl ⟨j, by rw [hj, Bool.eq_not.2 hu]⟩
    · exact .inl (.cons h₂ r' (hr.trans (funext all₂).symm) (.inl ⟨h0, fun t => (only t v rfl 0).resolve_left fun h => dec ⟨t, 0, h⟩⟩))

/-- If some machine can wait for ever, with any number of machines, then with `d + 1` some machine can wait for ever or two can decide differently. -/
theorem waiting_cutoff (hd : 0 < d) (legal : Legal d A) (hn : 0 < n) (h : Hangs d n A) : Hangs d (d + 1) A ∨ Disagrees d (d + 1) A := by
  obtain ⟨r, p, hp⟩ := h
  obtain ⟨x', fit, -⟩ := exists_fit hd hn (r.input 0) true
  have f : Fails d A 0 x' := Classical.byContradiction fun f => by
    -- If it cannot fail, it keeps up for ever, and then machine 0 waits for ever.
    obtain ⟨r', h, wait⟩ := Run.build (A := A) (I := fun k a => Fits (full (r.input k)) (full a) ∧ ¬ Fails d A k a) (D := fun _ c => c 0 = none) ⟨fit, f⟩ fun k a ⟨fit, f⟩ => by
      obtain ⟨i, ri, e⟩ := r.step k
      have e : r.input (k + 1) = next (r.input k) i := funext e
      obtain ⟨i', c', h, fit', h0⟩ := (fails_or_follows hd legal hn fit ri (hp k)).resolve_left f
      exact ⟨i', c', h, ⟨e ▸ fit', fun ⟨r', hr, g⟩ => f (.cons h r' hr (g.imp (⟨h0, ·⟩) fun g v => .inr (g v)))⟩, h0⟩
    exact f ⟨r', h, .inl wait⟩
  obtain ⟨r', -, h | h⟩ := f
  · exact .inl ⟨r', 0, h⟩
  · obtain ⟨t, p, h0⟩ := h false; obtain ⟨s, q, h1⟩ := h true
    exact .inr ⟨r', t, p, s, q, h0, h1⟩
/-- **Checking `d + 1` machines is enough.** -/
theorem cutoff (hd : 0 < d) (legal : Legal d A) (h : Solves d (d + 1) A) (n : Nat) (hn : 0 < n) : Solves d n A :=
  ⟨fun b => h.1 (agreement_cutoff hd legal hn b), fun b => (waiting_cutoff hd legal hn b).elim h.2 h.1⟩
end Machines
