import Strip
/-! # Near reversals, part 1: a top card passes over spread-out low cards -/
namespace Win
variable {m : Nat}

/-- Fillers `F` (those from position `o` on) with low cards inserted: `(c, b)` puts `b` after `c` fillers. -/
def st : Nat → List Nat → List (Nat × Nat) → List Nat
  | _, F, [] => F
  | o, F, (c, b) :: t => F.take (c - o) ++ b :: st c (F.drop (c - o)) t

/-- position of the first low card -/
def hd (e : Nat) : List (Nat × Nat) → Nat
  | [] => e
  | (c, _) :: _ => c

/-- consecutive low cards are at least `g` fillers apart -/
def Spaced (g : Nat) : Nat → Nat → List (Nat × Nat) → Prop
  | o, e, [] => o + g ≤ e
  | o, e, (c, _) :: t => o + g ≤ c ∧ Spaced g c e t

/-- lower the positions -/
def sub (d : Nat → Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (c, b) :: t => (c - d 0, b) :: sub (fun i => d (i + 1)) t

/-- number of flagged low cards -/
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | h + 1 => (if f 0 then 1 else 0) + cnt (fun i => f (i + 1)) h

theorem Spaced.hd_le {g o e : Nat} {cs : List (Nat × Nat)} (h : Spaced g o e cs) : o + g ≤ hd e cs := by
  cases cs with
  | nil => exact h
  | cons p t => exact h.1

theorem Spaced.len_le {g o e : Nat} {cs : List (Nat × Nat)} (h : Spaced g o e cs) : o + g ≤ e := by
  induction cs generalizing o with
  | nil => exact h
  | cons p t ih => have := h.1; have := ih h.2; omega

theorem Spaced.sub {g o o' e d0 : Nat} {cs : List (Nat × Nat)} (h : Spaced (g + d0) o e cs) (ho : o' ≤ o) (hd0 : 1 ≤ d0)
    (d : Nat → Nat) (hd : ∀ i, d i ≤ d0) : Spaced g o' (e - 1) (Win.sub d cs) := by
  induction cs generalizing o o' d with
  | nil => simp only [Win.sub, Spaced] at *; omega
  | cons p t ih =>
    obtain ⟨c, b⟩ := p
    have h1 := h.1
    have h2 := hd 0
    exact ⟨by omega, ih h.2 (by omega) _ (fun i => hd (i + 1))⟩

theorem Spaced.mono {g g' o o' e : Nat} {cs : List (Nat × Nat)} (h : Spaced g o e cs) (hg : g' ≤ g) (ho : o' ≤ o) :
    Spaced g' o' e cs := by
  induction cs generalizing o o' with
  | nil => simp only [Spaced] at *; omega
  | cons p t ih => exact ⟨by have := h.1; omega, ih h.2 (Nat.le_refl _)⟩

theorem sub_sub (d d' : Nat → Nat) (cs : List (Nat × Nat)) : sub d' (sub d cs) = sub (fun i => d i + d' i) cs := by
  induction cs generalizing d d' with
  | nil => rfl
  | cons p t ih => obtain ⟨c, b⟩ := p; simp only [sub, ih, Nat.sub_sub]

theorem sub_length (d : Nat → Nat) (cs : List (Nat × Nat)) : (sub d cs).length = cs.length := by
  induction cs generalizing d with
  | nil => rfl
  | cons p t ih => simp only [sub, List.length_cons, ih]

theorem sub_snd (d : Nat → Nat) (cs : List (Nat × Nat)) : (sub d cs).map Prod.snd = cs.map Prod.snd := by
  induction cs generalizing d with
  | nil => rfl
  | cons p t ih => simp only [sub, List.map_cons, ih]

theorem st_pre (T F : List Nat) (o e : Nat) (cs : List (Nat × Nat)) (h : cs = [] ∨ o + T.length ≤ hd e cs) :
    st o (T ++ F) cs = T ++ st (o + T.length) F cs := by
  cases cs with
  | nil => rfl
  | cons p t =>
    obtain ⟨c, b⟩ := p
    rcases h with h | h
    · simp at h
    · simp only [hd] at h
      simp only [st]
      rw [List.take_append, List.drop_append, List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
        show c - o - T.length = c - (o + T.length) by omega]
      simp

theorem st_shift {e : Nat} (F : List Nat) (o : Nat) (cs : List (Nat × Nat)) (h : Spaced 0 (o + 1) e cs) :
    st (o + 1) F cs = st o F (sub (fun _ => 1) cs) := by
  induction cs generalizing F o with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨c, b⟩ := p
    have h1 := h.1
    simp only [st, sub]
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [show c' + 1 - (o + 1) = c' + 1 - 1 - o by omega, ih _ _ h.2, Nat.add_sub_cancel]

/-- what a pass does to the positions (the passing card is not counted among the fillers) -/
def lower (m : Nat) (f : Nat → Bool) (i : Nat) : Nat := if f i then m - 1 else 0

theorem quot_le (_ : 1 ≤ m) {a k r n : Nat} (h : m * a ≤ n) (h' : n = m * k + r) (hr : r < m) : a ≤ k := by
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  rw [Nat.mul_succ]; omega

/-- **The pass.**  `x` is larger than all other cards, the low cards are smaller than all fillers.  `x` goes to the end
without waste; flagged low cards jump over `x`, the others are jumped over. -/
theorem pass_low (hm : 2 ≤ m) (x : Nat) : ∀ (cs : List (Nat × Nat)) (f : Nat → Bool) (o k : Nat) (Q F : List Nat),
    Spaced m o (o + Q.length + F.length) cs → o + Q.length ≤ hd (o + Q.length + F.length) cs →
    (∀ y ∈ Q ++ F, y < x) → (∀ b ∈ cs.map Prod.snd, ∀ y ∈ Q ++ F, b < y) → (∀ b ∈ cs.map Prod.snd, b < x) →
    cnt f cs.length < m → F.length + cs.length = m * k + cnt f cs.length →
    ∃ N, Perf m N (Q ++ x :: st (o + Q.length) F cs) (st o (Q ++ F) (sub (lower m f) cs) ++ [x]) := by
  intro cs
  induction cs with
  | nil =>
    intro f o k Q F _ _ hx _ _ _ hk
    simp only [List.length_nil, cnt, Nat.add_zero] at hk
    exact ⟨k, ((perf_jR x k F hk (fun y hy => hx y (by simp [hy]))).ctx Q []).cast rfl (by simp [st]) (by simp [st, sub])⟩
  | cons p t ih =>
    obtain ⟨c, b⟩ := p
    intro f o k Q F hsp hQ hx hb hbx hr hk
    have hc := hsp.1
    have hsp' := hsp.2
    have hlen := hsp'.len_le
    have hhd := hsp'.hd_le
    simp only [hd] at hQ
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hb hbx
    obtain ⟨F1, F2, rfl, hF1⟩ := split_at F (c - (o + Q.length)) (by omega)
    simp only [List.length_append, List.length_cons, cnt] at *
    have hst : st (o + Q.length) (F1 ++ F2) ((c, b) :: t) = F1 ++ b :: st c F2 t := by
      simp only [st]; rw [← hF1, List.take_left, List.drop_left]
    have hdm := Nat.div_add_mod F1.length m
    have hmo := Nat.mod_lt F1.length (show m > 0 by omega)
    generalize F1.length / m = a at *
    generalize ht : F1.length % m = t0 at *
    obtain ⟨E, T, rfl, hT⟩ := split_last F1 t0 (by omega)
    rw [List.length_append] at hF1 hdm hk hsp' hsp hhd hlen
    rw [hst]
    have j1 : Perf m a (Q ++ x :: (E ++ T ++ b :: st c F2 t)) (Q ++ E ++ x :: (T ++ b :: st c F2 t)) :=
      ((perf_jR (m := m) x a E (by omega) (fun y hy => hx y (by simp [hy]))).ctx Q (T ++ b :: st c F2 t)).cast rfl
        (by simp) (by simp)
    cases hf : f 0 with
    | true =>
      simp only [hf, if_true] at hr hk
      obtain ⟨A0, U, hAU, hU⟩ := split_last (Q ++ E) (m - 1 - t0) (by simp; omega)
      have hA0 := congrArg List.length hAU
      simp only [List.length_append] at hA0
      have mem1 : ∀ y, y ∈ A0 ∨ y ∈ U → y ∈ Q ∨ y ∈ E := fun y hy => by
        have : y ∈ Q ++ E := by rw [hAU]; simpa using hy
        simpa using this
      obtain ⟨k', rfl⟩ := Nat.le.dest (quot_le (m := m) (by omega) (a := a) (k := k)
        (r := cnt (fun i => f (i + 1)) t.length) (n := E.length + T.length + F2.length + t.length) (by omega) (by omega)
        (by omega))
      rw [Nat.mul_add] at hk
      have e1 : c - (m - 1) + U.length + (T ++ F2).length = o + Q.length + (E.length + T.length + F2.length) := by
        rw [List.length_append]; omega
      have hpre := st_pre T F2 (c - t0) (o + Q.length + (E.length + T.length + F2.length)) t (.inr (by omega))
      rw [show c - t0 + T.length = c by omega] at hpre
      obtain ⟨N, hp⟩ := ih (fun i => f (i + 1)) (c - (m - 1)) k' U (T ++ F2)
        (by rw [e1]; exact hsp'.mono (Nat.le_refl _) (by omega)) (by rw [e1]; omega)
        (by
          intro y hy; simp only [List.mem_append] at hy
          rcases hy with h | h | h
          · apply hx; have := mem1 y (.inr h); simp; rcases this with h | h <;> simp [h]
          · apply hx; simp [h]
          · apply hx; simp [h])
        (by
          intro b' hb' y hy; simp only [List.mem_append] at hy
          rcases hy with h | h | h
          · apply hb.2 b' hb'; have := mem1 y (.inr h); simp; rcases this with h | h <;> simp [h]
          · apply hb.2 b' hb'; simp [h]
          · apply hb.2 b' hb'; simp [h]) hbx.2 (by omega) (by rw [List.length_append]; omega)
      have j2 := ((perf_jL (m := m) b 1 (U ++ x :: T) (by simp; omega) (by
        intro y hy; simp only [List.mem_append, List.mem_cons] at hy
        rcases hy with h | h | h
        · apply hb.1; have := mem1 y (.inr h); simp; rcases this with h | h <;> simp [h]
        · subst h; exact hbx.1
        · apply hb.1; simp [h])).ctx A0 (st c F2 t))
      have j3 := hp.ctx (A0 ++ [b]) []
      have j12 := (j1.to (b := A0 ++ (U ++ x :: T ++ [b]) ++ st c F2 t) (by rw [hAU]; simp)).trans j2
      refine ⟨a + 1 + N, ((j12.to ?_).trans j3).cast rfl (by simp) ?_⟩
      · rw [show c - (m - 1) + U.length = c - t0 by omega, hpre]; simp
      · simp only [sub, lower, hf, if_true, st]
        have e2 : Q ++ (E ++ T ++ F2) = A0 ++ (U ++ (T ++ F2)) := by
          rw [show Q ++ (E ++ T ++ F2) = (Q ++ E) ++ (T ++ F2) by simp, hAU]; simp
        rw [e2, show c - (m - 1) - o = A0.length by omega, List.take_left, List.drop_left]
        simp; rfl
    | false =>
      simp only [hf, Bool.false_eq_true, if_false] at hr hk
      obtain ⟨F3, F4, rfl, hF3⟩ := split_at F2 (m - 1 - t0) (by omega)
      rw [List.length_append] at hk hsp' hsp hhd hlen
      obtain ⟨k', rfl⟩ := Nat.le.dest (quot_le (m := m) (by omega) (a := a + 1) (k := k)
        (r := cnt (fun i => f (i + 1)) t.length)
        (n := E.length + T.length + (F3.length + F4.length) + (t.length + 1)) (by rw [Nat.mul_succ]; omega) (by omega)
        (by omega))
      rw [Nat.mul_add, Nat.mul_succ] at hk
      have e1 : c + F3.length + F4.length = o + Q.length + (E.length + T.length + (F3.length + F4.length)) := by omega
      have hpre := st_pre F3 F4 c (o + Q.length + (E.length + T.length + (F3.length + F4.length))) t (.inr (by omega))
      obtain ⟨N, hp⟩ := ih (fun i => f (i + 1)) c k' F3 F4 (by rw [e1]; exact hsp') (by rw [e1]; omega)
        (by intro y hy; apply hx; simp only [List.mem_append] at hy ⊢; rcases hy with h | h <;> simp [h])
        (by intro b' hb' y hy; apply hb.2 b' hb'; simp only [List.mem_append] at hy ⊢; rcases hy with h | h <;> simp [h])
        hbx.2 (by omega) (by omega)
      have j2 := ((perf_jR (m := m) x 1 (T ++ b :: F3) (by simp; omega) (by
        intro y hy; simp only [List.mem_append, List.mem_cons] at hy
        rcases hy with h | h | h
        · apply hx; simp [h]
        · subst h; exact hbx.1
        · apply hx; simp [h])).ctx (Q ++ E) (st (c + F3.length) F4 t))
      have j3 := hp.ctx (Q ++ E ++ T ++ [b]) []
      have j12 := (j1.to (b := Q ++ E ++ (x :: (T ++ b :: F3)) ++ st (c + F3.length) F4 t) (by rw [hpre]; simp)).trans j2
      refine ⟨a + 1 + N, ((j12.to (by simp)).trans j3).cast rfl (by simp) ?_⟩
      simp only [sub, lower, hf, Bool.false_eq_true, if_false, st]
      have e2 : Q ++ (E ++ T ++ (F3 ++ F4)) = (Q ++ E ++ T) ++ (F3 ++ F4) := by simp
      rw [e2, show c - 0 - o = (Q ++ E ++ T).length by simp; omega, List.take_left, List.drop_left]
      simp; rfl

end Win
