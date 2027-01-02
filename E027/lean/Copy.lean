import Words
/-! A small system can copy what a large one does in a round.
The heart is `copy_tally`: for the three numbers that a large machine hears there are three small ones that no guard can tell from them. -/
namespace Machines
variable {n d : Nat} {w : Net} {G H : Guard} {x : Fin n → Vote} {x' : Fin (d + 1) → Vote} {S : Fin n → Fin n → Bool}

/-- A looser guard allows whatever a stricter one allows. -/
theorem Guard.le.allows (h : G.le H) {f : Bool → Nat} {v : Bool} (a : H.allows d n f v) : G.allows d n f v := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n h.1) a.1, ?_⟩
  have some_vote : 0 < f false + f true := Nat.pos_of_ne_zero fun e => by have := a.1; simp [e] at this
  have b := a.2; have c := h.2
  cases hG : G.pred <;> cases hH : H.pred <;> cases v <;> simp_all <;> omega

/-! ### How many votes to hear -/

/-- The shares of two groups, and of both together. -/
theorem slot_parts (hd : 0 < d) (hn : 0 < n) (a b : Nat) : slot d n a ≤ slot d n (a + b) ∧ slot d n b ≤ slot d n (a + b) ∧ slot d n (a + b) ≤ slot d n a + slot d n b ∧
    (0 < slot d n a ↔ 0 < a) ∧ (0 < slot d n b ↔ 0 < b) :=
  ⟨slot_mono (by omega), slot_mono (by omega), slot_add hn a b, slot_pos hn hd, slot_pos hn hd⟩

/-- Of `f` zeros and `t` ones, any number `m` of votes from 2 up to their shares can be heard with both values among them. If `m` is odd, the majority stays the same. -/
theorem copy_split (hd : 0 < d) (hn : 0 < n) {f t m : Nat} (hf : 0 < f) (ht : 0 < t) (h2 : 2 ≤ m) (hm : m ≤ slot d n f + slot d n t) :
    ∃ f' t', f' ≤ slot d n f ∧ t' ≤ slot d n t ∧ f' + t' = m ∧ 0 < f' ∧ 0 < t' ∧ (m % 2 = 1 → (f' < t' ↔ f < t)) := by
  have s := slot_parts hd hn f t
  rcases Nat.lt_or_ge f t with h | h
  · have := slot_mono (d := d) (n := n) (Nat.le_of_lt h)
    exact ⟨m - min (slot d n t) (m - 1), min (slot d n t) (m - 1), by omega⟩
  · have := slot_mono (d := d) (n := n) h
    exact ⟨min (slot d n f) (m - 1), m - min (slot d n f) (m - 1), by omega⟩

/-- `most` always needs an even share, and not 0. -/
theorem Guard.fits.most {i : Bool} (f : G.fits d i w) (p : G.pred = .most) : 2 ≤ G.need ∧ G.need % 2 = 0 := by
  grind [Guard.fits, Guard.need]

/-- How many votes to hear if both values are around and the large machine heard the share `T`: also `T`, but at least 2, and an odd number if a tie could mislead `most`. -/
theorem copy_count {i : Bool} {Ks : List Guard} (fits : ∀ K ∈ Ks, K.fits d i w) (chain : ∀ K ∈ Ks, ∀ L ∈ Ks, K.le L ∨ L.le K) {T : Nat} (pos : 0 < T)
    (promise : ∀ c, w.hear = some c → c < T) (nc : w.hear = none → T = 1 → ∀ K ∈ Ks, K.need ≠ 1) :
    ∃ m, 2 ≤ m ∧ m ≤ max T 2 ∧ (∀ c, w.hear = some c → c < m) ∧
      ∀ K ∈ Ks, ((K.need < m ↔ K.need < T) ∨ K.pred = .all) ∧ (K.pred = .most → K.need < T → m % 2 = 1) := by
  by_cases F : ∃ M ∈ Ks, M.pred = .most ∧ M.need < T
  · obtain ⟨M, hM, pM, nM⟩ := F
    have eM := (fits M hM).most pM
    refine ⟨T - 1 + T % 2, by omega, by omega, fun c hc => by have := (fits M hM).2.2.2 c hc; omega, fun K hK => ⟨?_, by omega⟩⟩
    have eK := (fits K hK).most
    grind [Guard.le]
  · refine ⟨max T 2, by omega, Nat.le_refl _, fun c hc => by have := promise c hc; omega, fun K hK => ⟨.inl ?_, fun p l => absurd ⟨K, hK, p, l⟩ F⟩⟩
    cases hw : w.hear with
    | none => have := (nc hw · K hK); omega
    | some c => have := promise c hw; have := (fits K hK).2.2.2 c hw; omega

/-! ### One machine -/

/-- What can be heard in the small system is a matter of plain numbers. -/
theorem Guard.fits.hear {i : Bool} (fG : G.fits d i w) {f t b : Nat} (hf : f ≤ num x' (some false)) (ht : t ≤ num x' (some true)) (hb : b ≤ num x' none)
    (promise : ∀ c, w.hear = some c → c < f + t + b) : Tally.ok d (d + 1) w x' ⟨f, t, b⟩ :=
  ⟨hf, ht, hb, fun c hc => (small (fG.2.2.2 c hc).1).2 (promise c hc)⟩

/-- Two tallies look the same to a guard if both or neither have enough votes, the same values occur and, for `most`, the same one leads. If both values occur, `all` never writes. -/
theorem Guard.gives_small (hn : 0 < n) {K : Guard} (hK : K.need < d) {r : Tally} {f t b : Nat}
    (h : ((K.need < f + t ↔ K.need < slot d n (r.f + r.t)) ∧
        (K.need < slot d n (r.f + r.t) → (0 < f ↔ 0 < r.f) ∧ (0 < t ↔ 0 < r.t) ∧ (K.pred = .most → (f < t ↔ r.f < r.t)))) ∨
      (K.pred = .all ∧ 0 < f ∧ 0 < t ∧ (0 < r.f ∧ 0 < r.t ∨ slot d n (r.f + r.t) ≤ K.need))) :
    K.gives d (d + 1) (Tally.votes ⟨f, t, b⟩) = K.gives d n r.votes := by
  have e : ∀ v, K.allows d (d + 1) (Tally.votes ⟨f, t, b⟩) v ↔ K.allows d n r.votes v := fun v => by
    simp only [Guard.allows, small hK, ← lt_slot hn, Tally.votes_false, Tally.votes_true]
    cases p : K.pred <;> cases v <;> simp [p] at h ⊢ <;> omega
  funext u; cases u <;> simp [Guard.gives, e]

/-- If two fields match exactly, every large tally lacks one of the three kinds of votes, and the small field has the share of each kind. -/
theorem Exact.room (ex : Exact x x') {r : Tally} (ok : r.ok d n w x) :
    (r.f = 0 ∨ r.t = 0 ∨ r.b = 0) ∧ slot d n r.f ≤ num x' (some false) ∧ slot d n r.t ≤ num x' (some true) ∧ slot d n r.b ≤ num x' none := by
  obtain ⟨l0, l1, lb, -⟩ := ok
  refine ⟨?_, Nat.le_trans (slot_mono l0) (ex.2 _), Nat.le_trans (slot_mono l1) (ex.2 _), Nat.le_trans (slot_mono lb) (ex.2 _)⟩
  rcases ex.1 with f | ⟨v, f⟩ <;> have := num_zero.2 f
  · omega
  · cases v <;> omega

/-- **Whatever one large machine hears, a small machine can hear something that no guard can tell from it.** This is for fields with at most two of the kinds 0, 1 and blank (`Exact`), and it leaves out the corner. -/
theorem copy_tally (hd : 0 < d) (hn : 0 < n) {i : Bool} (fG : G.fits d i w) (fH : H.fits d i w) (le : G.le H ∨ H.le G) (ex : Exact x x') {r : Tally} (ok : r.ok d n w x)
    (nc : w.hear = none → 0 < r.f → 0 < r.t → slot d n (r.f + r.t) = 1 → ¬ ((G.need = 0 ∧ H.need = 1) ∨ (G.need = 1 ∧ H.need = 0))) :
    ∃ r' : Tally, r'.ok d (d + 1) w x' ∧ ∀ K ∈ [G, H], K.gives d (d + 1) r'.votes = K.gives d n r.votes := by
  have fits : ∀ K ∈ [G, H], K.fits d i w := by simp [fG, fH]
  have chain : ∀ K ∈ [G, H], ∀ L ∈ [G, H], K.le L ∨ L.le K := by grind [Guard.le]
  obtain ⟨two, l0, l1, lb⟩ := ex.room ok
  have s := slot_parts hd hn r.f r.t
  have s' := slot_parts hd hn (r.f + r.t) r.b
  have promise := fun c hc => (lt_slot hn).2 (ok.2.2.2 c hc)
  by_cases loud : 0 < r.f ∧ 0 < r.t ∧ ∃ K ∈ [G, H], K.need < slot d n (r.f + r.t)
  · -- Both values are around and some guard has enough votes.
    obtain ⟨f0, t0, loud⟩ := loud
    obtain ⟨m, h2, hm, keep, good⟩ := copy_count (T := slot d n (r.f + r.t)) fits chain (by omega) (fun c hc => by have := promise c hc; omega) fun quiet one => by
      have := nc quiet f0 t0 one; simp at loud ⊢; omega
    obtain ⟨f, t, lf, lt, e, pf, pt, maj⟩ := copy_split hd hn f0 t0 h2 (by omega)
    refine ⟨⟨f, t, 0⟩, fG.hear (by omega) (by omega) (Nat.zero_le _) fun c hc => by have := keep c hc; omega, fun K hK => Guard.gives_small hn (fits K hK).1 (by grind)⟩
  · -- Only one value is around, or no guard has enough votes.
    refine ⟨⟨slot d n r.f, slot d n (r.f + r.t) - slot d n r.f, slot d n r.b⟩, fG.hear l0 (by omega) lb fun c hc => by have := promise c hc; omega, fun K hK => ?_⟩
    have : ¬ (0 < r.f ∧ 0 < r.t ∧ K.need < slot d n (r.f + r.t)) := fun a => loud ⟨a.1, a.2.1, K, hK, a.2.2⟩
    exact Guard.gives_small hn (fits K hK).1 (.inl (by omega))

/-- In the corner a single vote is enough to copy one pair of results: the guard without a need takes some value, and the other one writes nothing. -/
theorem copy_corner (hd : 0 < d) (hn : 0 < n) {K L : Guard} {i : Bool} (fK : K.fits d i w) (fL : L.fits d i w) (ex : Exact x x') {r : Tally} (ok : r.ok d n w x)
    (co : w.hear = none ∧ 0 < r.f ∧ 0 < r.t ∧ slot d n (r.f + r.t) = 1 ∧ K.need = 0 ∧ L.need = 1) {u v : Vote} (gu : K.gives d n r.votes u) (gv : L.gives d n r.votes v) :
    ∃ r' : Tally, r'.ok d (d + 1) w x' ∧ K.gives d (d + 1) r'.votes u ∧ L.gives d (d + 1) r'.votes v := by
  obtain ⟨quiet, f0, t0, one, k, l⟩ := co
  obtain ⟨-, l0, l1, -⟩ := ex.room ok
  have s := slot_parts hd hn r.f r.t
  have any := fK.2.1 k
  have still : ∀ f t, f + t = 1 → L.gives d (d + 1) (Tally.votes ⟨f, t, 0⟩) v := fun f t e => by
    rw [Guard.gives_small (r := r) hn fL.1 (.inl (by omega))]; exact gv
  match u with
  | none => exact absurd ⟨(lt_slot hn).1 (by simp; omega), by rw [any]; exact t0⟩ (gu true)
  | some false => exact ⟨⟨1, 0, 0⟩, fL.hear (by omega) (Nat.zero_le _) (Nat.zero_le _) (by simp [quiet]), by simp [Guard.gives, Guard.allows, any, k, hd], still 1 0 rfl⟩
  | some true => exact ⟨⟨0, 1, 0⟩, fL.hear (Nat.zero_le _) (by omega) (Nat.zero_le _) (by simp [quiet]), by simp [Guard.gives, Guard.allows, any, k, hd], still 0 1 rfl⟩

/-! ### All machines -/

/-- What a large machine hears is a tally that keeps the network's promise. -/
theorem Net.ok.tally (ok : Net.ok d n w S) (q : Fin n) : (tallyOf x (S q)).ok d n w x :=
  ⟨heard_le x _ _, heard_le x _ _, count_mono fun p => by simp, fun c hc => by have := ok.1 c hc q; rwa [← heard_sum x (S q)] at this⟩

/-- To copy a round, match what each large machine hears by a small tally: one tally for all results or, if the machines need not hear the same, one for each pair of results. -/
theorem copies_of (ok : Net.ok d n w S)
    (h : ∀ q, ∀ r : Tally, r.votes = heard x (S q) → r.ok d n w x →
      (∃ r' : Tally, r'.ok d (d + 1) w x' ∧ ∀ K ∈ [G, H], K.gives d (d + 1) r'.votes = K.gives d n r.votes) ∨
      (w.same ≠ true ∧ ∀ u v, G.gives d n r.votes u → H.gives d n r.votes v →
        ∃ r' : Tally, r'.ok d (d + 1) w x' ∧ G.gives d (d + 1) r'.votes u ∧ H.gives d (d + 1) r'.votes v)) :
    Copies w G H x S x' := by
  intro m y' z' p
  have h := fun q => h q _ (tallyOf_votes x _) (ok.tally q)
  simp only [tallyOf_votes] at h
  by_cases s : w.same = true
  · obtain ⟨r, o, e⟩ := (h (m 0)).resolve_right fun c => c.1 s
    refine round2_iff.2 ⟨fun _ => r, fun _ => o, fun _ _ _ => rfl, fun j => ?_⟩
    rw [e G (by simp), e H (by simp), ok.2 s (m 0) (m j)]; exact p j
  · have c : ∀ j, ∃ r : Tally, r.ok d (d + 1) w x' ∧ G.gives d (d + 1) r.votes (y' j) ∧ H.gives d (d + 1) r.votes (z' j) := fun j => by
      rcases h (m j) with ⟨r, o, e⟩ | c
      · exact ⟨r, o, by rw [e G (by simp), e H (by simp)]; exact p j⟩
      · exact c.2 _ _ (p j).1 (p j).2
    obtain ⟨r, hr⟩ := Classical.skolem.1 c
    exact round2_iff.2 ⟨r, fun j => (hr j).1, fun t => absurd t s, fun j => (hr j).2⟩

/-- **Outside the corner, a small system can copy every round.** -/
theorem copy (hd : 0 < d) (hn : 0 < n) {b : Bool} (fG : G.fits d b w) (fH : H.fits d b w) (le : G.le H ∨ H.le G) (ex : Exact x x')
    (ok : Net.ok d n w S) (nc : ∀ q, ¬ Corner d n w G H x (S q)) : Copies w G H x S x' := by
  refine copies_of ok fun q r e o => ?_
  by_cases co : w.hear = none ∧ 0 < r.f ∧ 0 < r.t ∧ slot d n (r.f + r.t) = 1 ∧ ((G.need = 0 ∧ H.need = 1) ∨ (G.need = 1 ∧ H.need = 0))
  · obtain ⟨quiet, f0, t0, one, needs⟩ := co
    refine .inr ⟨fun s => nc q ?_, fun u v gu gv => ?_⟩
    · rw [Corner, ← e]; exact ⟨s, quiet, Bool.forall_bool.2 ⟨f0, t0⟩, one, needs⟩
    · rcases needs with needs | needs
      · exact copy_corner hd hn fG fH ex o ⟨quiet, f0, t0, one, needs⟩ gu gv
      · exact (copy_corner hd hn fH fG ex o ⟨quiet, f0, t0, one, needs.symm⟩ gv gu).imp fun _ c => ⟨c.1, c.2.symm⟩
  · exact .inl (copy_tally hd hn fG fH le ex o fun quiet f0 t0 one needs => co ⟨quiet, f0, t0, one, needs⟩)

/-- If both guards are `all`, copying also works from a field without blanks. -/
theorem copy_all (hd : 0 < d) (hn : 0 < n) {b : Bool} (fG : G.fits d b w) (fH : H.fits d b w) (aG : G.pred = .all) (aH : H.pred = .all) (rich : Rich x x')
    (ok : Net.ok d n w S) : Copies w G H x S x' := by
  refine copies_of ok fun q r _ o => .inl ?_
  have s := slot_parts hd hn r.f r.t
  have all : ∀ K ∈ [G, H], K.fits d b w ∧ K.pred = .all := by simp [fG, fH, aG, aH]
  by_cases one : (r.f = 0 ∨ r.t = 0) ∧ ∃ K ∈ [G, H], K.need < slot d n (r.f + r.t)
  · -- Only one value was heard, often enough for some guard: hear the share of it. That keeps the promise, as `all` needs the promised share.
    obtain ⟨one, L, hL, nL⟩ := one
    have need := mt (all L hL).1.2.1 (by simp [all L hL])
    exact ⟨⟨slot d n r.f, slot d n r.t, 0⟩, fG.hear (Nat.le_trans (slot_mono o.1) (rich.2.2 _)) (Nat.le_trans (slot_mono o.2.1) (rich.2.2 _)) (Nat.zero_le _) fun c hc => by
      have := (all L hL).1.2.2.2 c hc; omega, fun K hK => Guard.gives_small hn (all K hK).1.1 (.inl (by omega))⟩
  · -- Otherwise nobody writes anything: hear everybody, as both values are among them.
    refine ⟨⟨num x' (some false), num x' (some true), 0⟩, fG.hear (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _) fun c hc => ?_,
      fun K hK => Guard.gives_small hn (all K hK).1.1 (.inr ⟨(all K hK).2, num_pos.2 (rich.2.1 _), num_pos.2 (rich.2.1 _), ?_⟩)⟩
    · have := num_sum x'; have := num_zero.2 rich.1; have := (fG.2.2.2 c hc).1; omega
    · have : ¬ ((r.f = 0 ∨ r.t = 0) ∧ K.need < slot d n (r.f + r.t)) := fun a => one ⟨a.1, K, hK, a.2⟩
      omega
end Machines
