import LWords
/-! Single rounds with leaders: what they mean in plain terms, and what the small system can do in them. -/
namespace Machines
variable {n d : Nat} {stamped f : Bool} {k : Link} {G H : Guard} {l : Fin n} {X : Sent n} {x y z s : Fin n → Vote}

/-! ### The three ways to send -/

/-- One field is the special case where the same field is filled twice. -/
theorem Link.round_iff : k.round d n l G X y ↔ k.round2 d n l G G X y y := by
  constructor
  · rintro ⟨S, ok, h⟩; refine ⟨S, ok, fun p => ?_⟩; have := h p; split <;> simp_all
  · rintro ⟨S, ok, h⟩; refine ⟨S, ok, fun p => ?_⟩; have := h p; split <;> simp_all
theorem Link.round2.fst (r : k.round2 d n l G H X y z) : k.round d n l G X y := by
  obtain ⟨S, ok, h⟩ := r; refine ⟨S, ok, fun p => ?_⟩; have := h p; split <;> simp_all
theorem Link.round2.swap (r : k.round2 d n l G H X y z) : k.round2 d n l H G X z y := by
  obtain ⟨S, ok, h⟩ := r; refine ⟨S, ok, fun p => ?_⟩; have := h p; split <;> simp_all

/-- Outside a `cast` round all messages count. -/
theorem Link.counts_all (h : k.way ≠ .cast) (S : Fin n → Bool) : k.counts l S = S := by
  funext q; cases e : k.way <;> simp_all [Link.counts]
/-- In a `cast` round only the leader's message counts. -/
theorem Link.counts_cast (h : k.way = .cast) (S : Fin n → Bool) : k.counts l S = fun q => S l && q == l := by
  funext q; by_cases e : q = l
  · subst e; simp [Link.counts, h]
  · simp [Link.counts, h, beq_eq_false_iff_ne.2 e]
/-- The leader is heard by promise only in `cast` rounds. -/
theorem Link.fits.no_lead (fk : k.fits d stamped f G) (h : k.way ≠ .cast) : k.lead = false := Bool.eq_false_iff.2 fun e => h (fk.2.2.1 e)

/-- An `all` round is a round of the basic language. -/
theorem Link.round2_all (fk : k.fits d stamped f G) (w : k.way = .all) :
    k.round2 d n l G H X y z ↔ ∃ S, k.net.ok d n S ∧ ∀ p, G.gives d n (X (S p)) (y p) ∧ H.gives d n (X (S p)) (z p) := by
  have e := Link.counts_all (k := k) (l := l) (by simp [w])
  have nl := fk.no_lead (by simp [w])
  simp [Link.round2, Link.ok, Net.ok, w, e, nl]
theorem Link.round2_plain (fk : k.fits d stamped f G) (w : k.way = .all) : k.round2 d n l G H (heard s) y z ↔ Machines.round2 d n k.net G H s y z := Link.round2_all fk w
theorem Link.round_plain (fk : k.fits d stamped f G) (w : k.way = .all) : k.round d n l G (heard s) y ↔ Machines.round d n k.net G s y := by
  rw [Link.round_iff, Link.round2_plain fk w, Machines.round_iff]

/-- In a `conv` round only what the leader hears matters. -/
theorem Link.round2_conv (fk : k.fits d stamped f G) (w : k.way = .conv) :
    k.round2 d n l G H X y z ↔ ∃ S, (∀ c, k.net.hear = some c → c * n < d * count S) ∧ (G.gives d n (X S) (y l) ∧ H.gives d n (X S) (z l)) ∧ ∀ p, p ≠ l → y p = none ∧ z p = none := by
  have e := Link.counts_all (k := k) (l := l) (by simp [w])
  have nl := fk.no_lead (by simp [w])
  simp only [Link.round2, Link.ok, w, e, nl, true_and, true_implies]
  constructor
  · rintro ⟨S, ok, h⟩
    exact ⟨S l, fun c hc => ok.1 c hc l rfl, by simpa using h l, fun p hp => by simpa [hp] using h p⟩
  · rintro ⟨S, ok, h, o⟩
    refine ⟨fun _ => S, ⟨fun c hc p _ => ok c hc, fun _ _ _ => rfl, by simp⟩, fun p => ?_⟩
    by_cases hp : p = l
    · subst hp; simpa using h
    · simpa [hp] using o p hp

/-- What is sent says that the leader has the vote `u`, and who hears nobody has heard nothing. -/
def Says {n : Nat} (X : Sent n) (l : Fin n) (u : Vote) : Prop := (∀ v, 0 < X (fun q => q == l) v ↔ u = some v) ∧ ∀ v, X (fun _ => false) v = 0
theorem says_heard (s : Fin n → Vote) (l : Fin n) : Says (heard s) l (s l) := by
  refine ⟨fun v => ?_, fun v => count_zero.2 fun q => rfl⟩
  rw [heard, count_pos]; exact ⟨fun ⟨q, h⟩ => by simp at h; rw [← h.1, h.2], fun h => ⟨l, by simp [h]⟩⟩
theorem says_inputs (stamped : Bool) (a : Fin n → Bool) (τ : Fin n → Nat) (l : Fin n) : Says (inputs stamped a τ) l (some (a l)) := by
  cases stamped with
  | false => exact says_heard (fun p => some (a p)) l
  | true =>
    have one : 0 < count fun q => q == l := count_pos.2 ⟨l, by simp⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · simp only [inputs, if_true, latest]; split
      next h => obtain ⟨q, hq, e, -⟩ := h; simp at hq; subst hq; simp [one, e]
      next h =>
        refine ⟨fun h => absurd h (Nat.lt_irrefl 0), fun e => absurd ⟨l, by simp, Option.some.inj e, fun r hr => ?_⟩ h⟩
        simp at hr; subst hr; right; refine ⟨rfl, ?_⟩; rw [Option.some.inj e]; cases v <;> simp
    · simp only [inputs, if_true, latest]; rw [if_neg]; rintro ⟨q, hq, -⟩; cases hq

/-- The guard of a `cast` round takes what the leader said. -/
theorem Guard.gives_said (hd : 0 < d) (g : G.need = 0) (p : G.pred = .any) {h : Bool → Nat} {u w : Vote} (e : ∀ v, 0 < h v ↔ u = some v) : G.gives d n h w ↔ w = u := by
  have a : ∀ v, G.allows d n h v ↔ u = some v := fun v => by
    rw [← e, Guard.allows, g, p]
    refine ⟨And.right, fun h' => ⟨?_, h'⟩⟩
    have : 0 < h false + h true := by cases v <;> omega
    simpa using Nat.mul_pos hd this
  cases w with
  | none => simp only [Guard.gives, a]; cases u <;> simp
  | some w => simp only [Guard.gives, a]; exact eq_comm
/-- In a `cast` round everybody gets the leader's vote, or nothing if the message was lost. Two fields get the same. -/
theorem Link.round2_cast (hd : 0 < d) (fG : k.fits d stamped f G) (fH : k.fits d stamped f H) (w : k.way = .cast) {u : Vote} (says : Says X l u) :
    k.round2 d n l G H X y z ↔ ∃ S : Fin n → Bool, (k.net.same = true → ∀ p q, S p = S q) ∧ (k.lead = true → ∀ p, S p = true) ∧ ∀ p, (y p = if S p then u else none) ∧ z p = y p := by
  have ⟨g, free⟩ := fG.2.1 w
  have key : ∀ (S : Fin n → Bool) (K : Guard), K.need = 0 → K.pred = .any → ∀ v, K.gives d n (X (k.counts l S)) v ↔ v = if S l then u else none := fun S K k0 kp v => by
    refine Guard.gives_said hd k0 kp fun v => ?_
    rw [Link.counts_cast w]
    cases S l
    · simp [says.2]
    · simpa using says.1 v
  have kG := fun S => key S G g (fG.1.2.1 g)
  have kH := fun S => key S H (fH.2.1 w).1 (fH.1.2.1 (fH.2.1 w).1)
  simp only [Link.round2, Link.ok, w, free, kG, kH]
  constructor
  · rintro ⟨S, ⟨-, same, lead⟩, h⟩
    refine ⟨fun p => S p l, fun e p q => congrFun (same e p q) l, lead, fun p => ?_⟩
    have := h p; simp at this; exact ⟨this.1, this.2.trans this.1.symm⟩
  · rintro ⟨S, same, lead, h⟩
    exact ⟨fun p _ => S p, ⟨by simp, fun e p q => by simp only [same e p q], lead⟩, fun p => by simpa using ⟨(h p).1, (h p).2.trans (h p).1⟩⟩

/-! ### Facts for any number of machines -/

/-- All can hear everybody, so nothing ever gets stuck. -/
theorem Link.fits.hear_all (fk : k.fits d stamped f G) (hn : 0 < n) : k.ok d n l fun _ (_ : Fin n) => true :=
  ⟨fun c hc _ _ => by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (fk.1.2.2.2 c hc).1 hn, fun _ _ _ => rfl, fun _ _ => rfl⟩
theorem Link.round_total (fk : k.fits d stamped f G) (hn : 0 < n) (X : Sent n) : ∃ y, k.round d n l G X y := by
  obtain ⟨u, hu⟩ := G.total d n (X (k.counts l fun _ => true))
  refine ⟨fun p => if k.way = .conv ∧ p ≠ l then none else u, _, fk.hear_all hn, fun p => ?_⟩
  by_cases c : k.way = .conv ∧ p ≠ l
  · simp only [if_pos c]
  · simp only [if_neg c]; exact hu
/-- A second field can always be filled from the same messages. -/
theorem Link.round.other (r : k.round d n l G X y) (H : Guard) : ∃ z, k.round2 d n l G H X y z := by
  obtain ⟨S, ok, h⟩ := r
  have := fun p => H.total d n (X (k.counts l (S p)))
  obtain ⟨u, hu⟩ := Classical.skolem.1 this
  refine ⟨fun p => if k.way = .conv ∧ p ≠ l then none else u p, S, ok, fun p => ?_⟩
  have := h p
  by_cases c : k.way = .conv ∧ p ≠ l
  · simp only [if_pos c] at this ⊢; exact ⟨this, trivial⟩
  · simp only [if_neg c] at this ⊢; exact ⟨this, hu p⟩
/-- Only values that were sent can be written. -/
theorem Link.round_values (r : k.round d n l G (heard s) y) {p : Fin n} {v : Bool} (h : y p = some v) : ∃ q, s q = some v := by
  obtain ⟨S, _, g⟩ := r
  have g := g p; split at g
  · rw [h] at g; cases g
  · rw [h] at g; exact num_pos.1 (Nat.lt_of_lt_of_le (Guard.allows.pos g) (heard_le ..))
/-- If nothing was sent, nothing is written, and this can always happen. -/
theorem Link.round_blank (fk : k.fits d stamped f G) (hn : 0 < n) : k.round d n l G (heard fun _ => none) fun _ => none := by
  obtain ⟨y, r⟩ := Link.round_total (l := l) fk hn (heard fun _ => none)
  have : y = fun _ => none := funext fun p => Option.eq_none_iff_forall_ne_some.2 fun v e => by obtain ⟨q, hq⟩ := Link.round_values r e; cases hq
  rwa [this] at r
end Machines
