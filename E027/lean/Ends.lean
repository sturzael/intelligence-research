import Paths
/-! How a path ends: with a wanted decision, or with an undecided machine. -/
namespace Machines
variable {n d : Nat}

/-! ### One round -/
variable {w : Net} {K : Guard}

/-- After the inputs, a guard that is not `all` is `any`. -/
theorem Guard.fits.any (f : K.fits d false w) (h : K.pred ≠ .all) : K.pred = .any := by
  have := f.2.2.1; revert h this; cases K.pred <;> simp

/-- Under every guard, a machine that hears only `v`'s, and enough of them, may write `v`. -/
theorem Guard.takes {h : Bool → Nat} {v : Bool} (only : h (!v) = 0) (enough : K.need * n < d * (h false + h true)) : K.gives d n h (some v) := by
  have : h false + h true ≠ 0 := fun z => by rw [z] at enough; exact Nat.not_lt_zero _ enough
  refine ⟨enough, ?_⟩; cases v <;> simp at only <;> cases K.pred <;> simp <;> omega

/-- What one machine heard, as three numbers. -/
theorem round_one {x y : Fin n → Vote} (r : round d n w K x y) (p : Fin n) : ∃ t : Tally, t.ok d n w x ∧ K.gives d n t.votes (y p) := by
  obtain ⟨t, ok, _, g⟩ := round2_iff.1 (round_iff.1 r); exact ⟨t p, ok p, (g p).1⟩

/-- All can hear everybody. -/
theorem round_everybody (hn : 0 < n) (f : K.fits d false w) {x y : Fin n → Vote} (h : ∀ p, K.gives d n (fun v => num x (some v)) (y p)) : round d n w K x y :=
  ⟨fun _ _ => true, ⟨fun c hc _ => by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (f.2.2.2 c hc).1 hn, fun _ _ _ => rfl⟩, h⟩

/-- In the small system all can hear the same votes: any numbers of zeros, ones and blanks that were sent and are enough for the network. -/
theorem round_same (f : K.fits d false w) {x' y' : Fin (d + 1) → Vote} (t : Tally) (hf : t.f ≤ num x' (some false)) (ht : t.t ≤ num x' (some true)) (hb : t.b ≤ num x' none)
    (ok : ∀ c, w.hear = some c → c < t.f + t.t + t.b) (h : ∀ j, K.gives d (d + 1) t.votes (y' j)) : round d (d + 1) w K x' y' :=
  round_iff.2 (round2_iff.2 ⟨fun _ => t, fun _ => ⟨hf, ht, hb, fun c hc => (small (f.2.2.2 c hc).1).2 (ok c hc)⟩, fun _ _ _ => rfl, fun j => ⟨h j, h j⟩⟩)

/-- Every vote supports `v`, except that under `all` only the `v`'s do. -/
theorem count_supports (x : Fin n → Vote) (v : Bool) :
    count (fun q => supports (some (.last w K)) v (x q)) = if K.pred = .all then num x (some v) else num x (some false) + num x (some true) := by
  simp only [supports]; split
  · rfl
  · have := num_sum x; have : num x none + count (fun q => x q != none) = n := count_not _; omega

/-- Where a large machine wrote `v`, more than the needed share of all machines had sent support for it. -/
theorem round_support (hn : 0 < n) {x y : Fin n → Vote} (r : round d n w K x y) {p : Fin n} {v : Bool} (hp : y p = some v) :
    K.need < slot d n (count fun q => supports (some (.last w K)) v (x q)) := by
  obtain ⟨t, ⟨hf, ht, _⟩, g⟩ := round_one r p; rw [hp] at g
  refine Nat.lt_of_lt_of_le ((lt_slot hn).2 g.1) (slot_mono ?_)
  rw [count_supports]; split
  next e => have only := g.2; rw [e] at only; cases v <;> simp at only ⊢ <;> omega
  next => exact Nat.add_le_add hf ht

/-- Where `v` was sent and has enough support, all small machines can write `v`. For `any` they hear everybody, for `all` only the `v`'s. -/
theorem round_fire (f : K.fits d false w) {x' : Fin (d + 1) → Vote} {v : Bool} (hv : ∃ j, x' j = some v)
    (h : K.need < count fun j => supports (some (.last w K)) v (x' j)) : round d (d + 1) w K x' fun _ => some v := by
  rw [count_supports] at h; split at h
  next e =>
    have ok c (hc : w.hear = some c) : c < num x' (some v) := (f.2.2.2 c hc).2.elim (fun z => by cases e ▸ f.2.1 z) (· ▸ h)
    cases v
    · exact round_same f ⟨_, 0, 0⟩ (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _) ok fun _ => K.takes rfl ((small f.1).2 h)
    · exact round_same f ⟨0, _, 0⟩ (Nat.zero_le _) (Nat.le_refl _) (Nat.zero_le _) (by simpa using ok) fun _ => K.takes rfl ((small f.1).2 (by simpa using h))
  next e => exact round_everybody (Nat.succ_pos d) f fun _ => ⟨(small f.1).2 h, by rw [f.any e]; exact num_pos.2 hv⟩

/-- From a field with both values, the small system can write both values again, or nobody writes anything. -/
theorem round_mixed (hd : 0 < d) (f : K.fits d false w) {x' : Fin (d + 1) → Vote} (m : Mixed x') : ∃ y', round d (d + 1) w K x' y' ∧ (Mixed y' ∨ ∀ j, y' j = none) := by
  have pos v := num_pos.2 (m v)
  by_cases e : K.pred = .any ∧ K.need < num x' (some false) + num x' (some true)
  · exact ⟨fun j => some (j == 0), round_everybody (Nat.succ_pos d) f fun _ => ⟨(small f.1).2 e.2, by rw [e.1]; exact pos _⟩, .inl fun
      | false => ⟨⟨1, by omega⟩, rfl⟩
      | true => ⟨0, rfl⟩⟩
  · refine ⟨fun _ => none, round_everybody (Nat.succ_pos d) f fun _ v a => e ⟨f.any fun all => ?_, (small f.1).1 a.1⟩, .inr fun _ => rfl⟩
    have := a.2; rw [all] at this; exact Nat.ne_of_gt (pos _) this

/-- If at most one value was sent and a large machine wrote nothing, it heard no more votes than its guard needs. So what the network promises is made up by these and the blanks. -/
theorem round_promise (hn : 0 < n) {x y : Fin n → Vote} (s : Single x) (r : round d n w K x y) {p : Fin n} (hp : y p = none) {c : Nat} (hc : w.hear = some c) :
    c < K.need + slot d n (num x none) := by
  obtain ⟨t, ⟨hf, ht, hb, ok⟩, g⟩ := round_one r p; rw [hp] at g
  obtain ⟨v, hv⟩ := s
  have zero : t.votes v = 0 := by have := num_zero.2 hv; cases v <;> simp only [Tally.votes_false, Tally.votes_true] <;> omega
  have few : ¬ K.need < slot d n (t.f + t.t) := fun l => g (!v) (K.takes (by simpa using zero) ((lt_slot hn).1 l))
  have := (lt_slot hn).2 (ok c hc)
  have := slot_add (d := d) hn (t.f + t.t) t.b
  have := slot_mono (d := d) (n := n) hb
  omega

/-- Then, in a small system with its share of blanks, all can hear all the blanks and only as many votes as the guard needs, so nobody writes anything. -/
theorem round_rest (hn : 0 < n) (f : K.fits d false w) {x y : Fin n → Vote} (s : Single x) (r : round d n w K x y) {p : Fin n} (hp : y p = none)
    {x' : Fin (d + 1) → Vote} (h : slot d n (num x none) ≤ num x' none) : round d (d + 1) w K x' fun _ => none := by
  refine round_same f ⟨min K.need (num x' (some false)), min (K.need - num x' (some false)) (num x' (some true)), num x' none⟩
    (Nat.min_le_right ..) (Nat.min_le_right ..) (Nat.le_refl _) (fun c hc => ?_) fun _ v a => ?_
  · have := round_promise hn s r hp hc; have := (f.2.2.2 c hc).1; have := num_sum x'; simp only; omega
  · have := (small f.1).1 a.1; simp only [Tally.votes_false, Tally.votes_true] at this; omega

/-- One round of `Path.fire_or_rest`: everybody hears everybody. -/
theorem round_fire_or_rest (hn : 0 < n) (f : K.fits d false w) {x y : Fin n → Vote} (r : round d n w K x y) {x' : Fin (d + 1) → Vote} {v : Bool} (hv : ∀ j, x' j = some v ∨ x' j = none)
    (h : slot d n (num x (some false) + num x (some true)) ≤ num x' (some v)) :
    round d (d + 1) w K x' (fun _ => some v) ∨ (round d (d + 1) w K x' (fun _ => none) ∧ ∀ p, y p = none) := by
  by_cases e : K.need < num x' (some false) + num x' (some true)
  · exact .inl (round_everybody (Nat.succ_pos d) f fun _ => K.takes (num_zero.2 fun j => by rcases hv j with h | h <;> simp [h]) ((small f.1).2 e))
  · refine .inr ⟨round_everybody (Nat.succ_pos d) f fun _ u a => e ((small f.1).1 a.1), fun p => ?_⟩
    obtain ⟨t, ⟨hf, ht, _⟩, g⟩ := round_one r p
    cases hy : y p with
    | none => rfl
    | some u =>
      rw [hy] at g
      have : K.need < slot d n (t.f + t.t) := (lt_slot hn).2 g.1
      have := slot_mono (d := d) (n := n) (Nat.add_le_add hf ht)
      cases v <;> omega

/-! ### Whole paths -/

/-- From a field with both values, the small system can end with both values, or with nothing written at all. -/
theorem Path.mixed (hd : 0 < d) (P : Path) (f : P.fits d false) {x' : Fin (d + 1) → Vote} (m : Mixed x') : ∃ y', P.run d (d + 1) x' y' ∧ (Mixed y' ∨ ∀ j, y' j = none) := by
  induction P generalizing x' with
  | last w K => exact round_mixed hd f m
  | more w K rest ih =>
    obtain ⟨z', r, m | e⟩ := round_mixed hd f.1 m
    · obtain ⟨y', ry, h⟩ := ih f.2 m; exact ⟨y', ⟨z', r, ry⟩, h⟩
    · cases (funext e : z' = fun _ => none); exact ⟨_, ⟨_, r, rest.blank f.2 (Nat.succ_pos d)⟩, .inr fun _ => rfl⟩

/-- If at most one value was sent and a large machine ends with nothing, a small system with its share of blanks can end with nothing written at all. -/
theorem Path.rest (hn : 0 < n) (P : Path) (f : P.fits d false) {x y : Fin n → Vote} (s : Single x) (r : P.run d n x y) {p : Fin n} (hp : y p = none)
    {x' : Fin (d + 1) → Vote} (h : slot d n (num x none) ≤ num x' none) : P.run d (d + 1) x' fun _ => none := by
  induction P generalizing x x' with
  | last w K => exact round_rest hn f s r hp h
  | more w K rest ih =>
    obtain ⟨z, r, ry⟩ := r
    by_cases e : ∃ q, z q = none
    · obtain ⟨q, hq⟩ := e; exact ⟨_, round_rest hn f.1 s r hq h, rest.blank f.2 (Nat.succ_pos d)⟩
    · -- Nobody is blank after this round, so every small field has its share of blanks.
      obtain ⟨z', r'⟩ := Path.total (.last w K) f.1 (Nat.succ_pos d) x'
      obtain ⟨v, hv⟩ := s
      refine ⟨z', r', ih f.2 ⟨v, fun q hq => ?_⟩ ry ?_⟩
      · obtain ⟨q, hq⟩ := round_values r hq; exact hv q hq
      · rw [num_zero.2 fun q hq => e ⟨q, hq⟩, slot_zero hn]; exact Nat.zero_le _

/-- If a large machine decides `v`, then `v` was sent, and any small field with a `v` and enough support for it also leads to `v`. -/
theorem wants (hd : 0 < d) (hn : 0 < n) {b : Option Path} (fb : ∀ P, b = some P → P.fits d false) {z c : Fin n → Vote} (r : tail d n b z c) {p : Fin n} {v : Bool} (hp : c p = some v) :
    (∃ q, z q = some v) ∧ ∀ z' : Fin (d + 1) → Vote, (∃ j, z' j = some v) → slot d n (count fun q => supports b v (z q)) ≤ count (fun j => supports b v (z' j)) →
      ∃ c', tail d (d + 1) b z' c' ∧ ∃ j, c' j = some v := by
  cases b with
  | none => cases r; exact ⟨⟨p, hp⟩, fun z' hz _ => ⟨z', rfl, hz⟩⟩
  | some P =>
    refine ⟨P.values r hp, fun z' hz h => ⟨fun _ => some v, ?_, ⟨0, Nat.lt_succ_of_lt hd⟩, rfl⟩⟩
    have f := fb P rfl
    cases P with
    | last w K => exact round_fire f hz (Nat.lt_of_lt_of_le (round_support hn r hp) h)
    | more w K rest =>
      obtain ⟨y, r, rc⟩ := r; obtain ⟨q, hq⟩ := rest.values rc hp
      exact ⟨_, round_fire f.1 hz (Nat.lt_of_lt_of_le (round_support hn r hq) h), rest.const f.2 v⟩

/-- If a large machine stays undecided, a small system with a quiet field can leave machine 0 undecided or decide both ways. -/
theorem Quiet.done (hd : 0 < d) (hn : 0 < n) {b : Option Path} (fb : ∀ P, b = some P → P.fits d false) {z c : Fin n → Vote} (r : tail d n b z c) {p : Fin n} (hp : c p = none)
    {z' : Fin (d + 1) → Vote} (q : Quiet z z') : ∃ c', tail d (d + 1) b z' c' ∧ (Mixed c' ∨ c' 0 = none) := by
  cases b with
  | none => cases r; exact ⟨z', rfl, q.imp_right fun q => q.elim (· 0) (·.2.2 ⟨p, hp⟩)⟩
  | some P =>
    rcases q with m | h | ⟨s, h, _⟩
    · obtain ⟨c', r, h⟩ := P.mixed hd (fb P rfl) m; exact ⟨c', r, h.imp_right (· 0)⟩
    · cases (funext h : z' = fun _ => none); exact ⟨_, P.blank (fb P rfl) (Nat.succ_pos d), .inr rfl⟩
    · exact ⟨_, P.rest hn (fb P rfl) s r hp h, .inr rfl⟩

/-- From `v`'s and blanks, either all can end with `v`, or there are so few votes that nobody writes anything, in the small system and in the large one. -/
theorem Path.fire_or_rest (hd : 0 < d) (hn : 0 < n) (Q : Path) (f : Q.fits d false) {y i : Fin n → Vote} (r : Q.run d n y i) {y' : Fin (d + 1) → Vote} {v : Bool}
    (hv : ∀ j, y' j = some v ∨ y' j = none) (h : slot d n (num y (some false) + num y (some true)) ≤ num y' (some v)) :
    Q.run d (d + 1) y' (fun _ => some v) ∨ (Q.run d (d + 1) y' (fun _ => none) ∧ ∀ p, i p = none) := by
  cases Q with
  | last w K => exact round_fire_or_rest hn f r hv h
  | more w K rest =>
    obtain ⟨z, r, ri⟩ := r
    rcases round_fire_or_rest hn f.1 r hv h with s | ⟨s, e⟩
    · exact .inl ⟨_, s, rest.const f.2 v⟩
    · cases (funext e : z = fun _ => none); exact .inr ⟨⟨_, s, rest.blank f.2 (Nat.lt_succ_of_lt hd)⟩, rest.blank_only ri⟩
end Machines
