import LRound
/-! What the small system can do in one round with leaders, and that `Holds` carries over from field to field. -/
namespace Machines
variable {n d : Nat} {stamped f : Bool} {k : Link} {G H : Guard} {l : Fin n} {l' : Fin (d + 1)} {x y z s : Fin n → Vote} {s' : Fin (d + 1) → Vote}

/-! ### Renaming machines -/

/-- One machine is one machine. -/
theorem count_eq : ∀ {n : Nat} (a : Fin n), count (fun i => i == a) = 1
  | 0, a => a.elim0
  | n + 1, a => by
    rw [count_succ]
    refine Fin.cases ?_ (fun a => ?_) a
    · rw [count_zero.2 fun i => by simp [Fin.succ_ne_zero]]; rfl
    · rw [if_neg (by simpa using (Fin.succ_ne_zero a).symm), count_congr (Q := fun i => i == a) fun i => by rw [Bool.eq_iff_iff]; simp [Fin.succ_inj], count_eq a]
/-- Renaming the machines does not change how many satisfy something. -/
theorem count_swap (a b : Fin n) (P : Fin n → Bool) : count (fun i => P (if i = a then b else if i = b then a else i)) = count P := by
  by_cases ab : a = b
  · subst ab; exact count_congr fun i => by by_cases h : i = a <;> simp [h]
  have at_ : ∀ (Q : Fin n → Bool) c, count (fun i => Q i && i == c) = if Q c then 1 else 0 := fun Q c => by
    cases h : Q c
    · simp [count_zero]; intro i hi e; subst e; simp_all
    · simp only [if_true]; rw [← count_eq c]; refine count_congr fun i => ?_; by_cases e : i = c <;> simp [e, h]
  have sp : ∀ Q : Fin n → Bool, count Q = (if Q a then 1 else 0) + ((if Q b then 1 else 0) + count fun i => (Q i && !(i == a)) && !(i == b)) := fun Q => by
    rw [count_split Q fun i => i == a, count_split (fun i => Q i && !(i == a)) fun i => i == b, at_, at_ (fun i => Q i && !(i == a))]; simp [Ne.symm ab]
  rw [sp, sp P]
  have : ∀ i, (P (if i = a then b else if i = b then a else i) && !(i == a) && !(i == b)) = (P i && !(i == a) && !(i == b)) := fun i => by
    by_cases h : i = a <;> by_cases h' : i = b <;> simp [h, h']
  rw [count_congr this]; simp [Ne.symm ab]; omega

/-- A field with at most one value can be matched exactly by copying, so that a chosen small machine copies a chosen large one. -/
theorem sample_at (hd : 0 < d) (hn : 0 < n) (s1 : Single s) (q : Fin n) (j₀ : Fin (d + 1)) : ∃ m : Fin (d + 1) → Fin n, Exact s (fun j => s (m j)) ∧ m j₀ = q := by
  obtain ⟨m, ⟨_, fits⟩, -, m0⟩ := sample_single hd hn s1 (fun _ => true) q rfl
  refine ⟨fun j => m (if j = 0 then j₀ else if j = j₀ then 0 else j), ⟨.inr s1, fun u => ?_⟩, ?_⟩
  · exact Nat.le_trans (fits u) (Nat.le_of_eq (count_swap 0 j₀ fun j => s (m j) == u).symm)
  · by_cases h : j₀ = 0 <;> simp [h, m0]
/-- A field with both values and no blanks that matches a large one. Any small machine can hold any value. -/
theorem rich_at (hd : 0 < d) (hn : 0 < n) (s : Fin n → Vote) (j₀ : Fin (d + 1)) (w : Bool) : ∃ s' : Fin (d + 1) → Vote, Rich s s' ∧ s' j₀ = some w := by
  obtain ⟨s', ⟨fill, mix, share⟩, -, s0⟩ := exists_rich hd hn s w (fun _ => false) nofun
  refine ⟨fun j => s' (if j = 0 then j₀ else if j = j₀ then 0 else j), ⟨fun j => fill _, fun v => ?_, fun v => ?_⟩, ?_⟩
  · refine num_pos.1 ?_; rw [num, count_swap 0 j₀ fun j => s' j == some v]; exact num_pos.2 (mix v)
  · exact Nat.le_trans (share v) (Nat.le_of_eq (count_swap 0 j₀ fun j => s' j == some v).symm)
  · by_cases h : j₀ = 0 <;> simp [h, s0]
/-- If the large field has no blanks, a rich match is exact. -/
theorem Rich.exact (hn : 0 < n) (r : Rich s s') (f : Filled s) : Exact s s' := ⟨.inl f, fun
  | none => by rw [num_zero.2 f, slot_zero hn]; exact Nat.zero_le _
  | some v => r.2.2 v⟩

/-! ### `all` rounds -/

/-- The large system's round, as far as the guards see it, with the table of who heard whom. -/
theorem Link.round2_table (fk : k.fits d stamped f G) (w : k.way = .all) (r : k.round2 d n l G H (heard s) y z) :
    ∃ S, Net.ok d n k.net S ∧ ∀ p, Pair d n G H s (S p) (y p) (z p) := (Link.round2_all fk w).1 r

/-- From an exact copy, in an `all` round every field made of votes that the large system wrote can be written. -/
theorem all_votes (hd : 0 < d) (hn : 0 < n) (fk : k.fits d stamped f G) (w : k.way = .all) (ex : Exact s s') (r : k.round d n l G (heard s) y)
    {y' : Fin (d + 1) → Vote} (h : ∀ j, ∃ q, y q = y' j) : k.round d (d + 1) l' G (heard s') y' := by
  obtain ⟨S, ok, g⟩ := (Link.round_plain fk w).1 r
  obtain ⟨m, hm⟩ := Classical.skolem.1 h
  exact (Link.round_plain fk w).2 (round_iff.2 (copy hd hn fk.1 fk.1 (.inl ⟨Nat.le_refl _, .inr (.inl rfl)⟩) ex ok
    (fun q co => by have := co.2.2.2.2; omega) m y' y' fun j => hm j ▸ ⟨g _, g _⟩))
/-- The same from a rich field with the guard `all`. -/
theorem all_votes_rich (hd : 0 < d) (hn : 0 < n) (fk : k.fits d stamped f G) (w : k.way = .all) (p : G.pred = .all) (rich : Rich s s') (r : k.round d n l G (heard s) y)
    {y' : Fin (d + 1) → Vote} (h : ∀ j, ∃ q, y q = y' j) : k.round d (d + 1) l' G (heard s') y' := by
  obtain ⟨S, ok, g⟩ := (Link.round_plain fk w).1 r
  obtain ⟨m, hm⟩ := Classical.skolem.1 h
  exact (Link.round_plain fk w).2 (round_iff.2 (copy_all hd hn fk.1 fk.1 p p rich ok m y' y' fun j => hm j ▸ ⟨g _, g _⟩))
/-- From both values without blanks, `any` can write every field without blanks. -/
theorem all_filled (fk : k.fits d stamped f G) (w : k.way = .all) (p : G.pred = .any) (fill : Filled s') (mix : Mixed s')
    {y' : Fin (d + 1) → Vote} (h : Filled y') : k.round d (d + 1) l' G (heard s') y' := by
  refine (Link.round_plain fk w).2 ⟨_, fk.1.hear_all (Nat.succ_pos d), fun j => ?_⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h j)
  rw [hv]; exact ⟨fk.1.enough (Nat.succ_pos d) fill, by rw [p]; exact num_pos.2 (mix v)⟩

/-! ### One machine -/

/-- What one large machine makes of an exactly copied field, a small one can make too. -/
theorem copy_one (hd : 0 < d) (hn : 0 < n) (fG : G.fits d f k.net) (fH : H.fits d f k.net) (le : G.le H ∨ H.le G) (ex : Exact s s') {S : Fin n → Bool}
    (ok : ∀ c, k.net.hear = some c → c * n < d * count S) {u v : Vote} (h : Pair d n G H s S u v) :
    ∃ S', (∀ c, k.net.hear = some c → c * (d + 1) < d * count S') ∧ Pair d (d + 1) G H s' S' u v := by
  obtain ⟨S', ok', h'⟩ := copy (w := ⟨k.net.hear, false⟩) hd hn fG fH le ex (S := fun _ => S) ⟨fun c hc _ => ok c hc, nofun⟩ (fun q co => by cases co.1)
    (fun _ => ⟨0, hn⟩) (fun _ => u) (fun _ => v) fun _ => h
  exact ⟨S' 0, fun c hc => ok'.1 c hc 0, h' 0⟩
/-- From a rich field: everything but a blank that comes from too few votes. -/
theorem rich_one (hd : 0 < d) (hn : 0 < n) (fG : G.fits d false k.net) (rich : Rich s s') {S : Fin n → Bool} (ok : ∀ c, k.net.hear = some c → c * n < d * count S) {u : Vote}
    (hu : u ≠ none) (h : G.gives d n (heard s S) u) :
    ∃ S', (∀ c, k.net.hear = some c → c * (d + 1) < d * count S') ∧ G.gives d (d + 1) (heard s' S') u := by
  rcases fG.any_or_all with p | p
  · obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hu
    refine ⟨fun _ => true, fun c hc => by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (fG.2.2.2 c hc).1 (Nat.succ_pos d), ?_⟩
    exact gives_everybody fG rich.1 rich.2.1 (by simp [p])
  · obtain ⟨S', ok', h'⟩ := copy_all (w := ⟨k.net.hear, false⟩) hd hn (G := G) (H := G) fG fG p p rich (S := fun _ => S) ⟨fun c hc _ => ok c hc, nofun⟩
      (fun _ => ⟨0, hn⟩) (fun _ => u) (fun _ => u) fun _ => ⟨h, h⟩
    exact ⟨S' 0, fun c hc => ok'.1 c hc 0, (h' 0).1⟩

/-! ### `cast` and `conv` rounds -/

/-- If the small leader sends what the large one sends, all votes written in a `cast` round can be copied in any way. Two fields get the same. -/
theorem cast_votes {X : Sent n} {X' : Sent (d + 1)} (hd : 0 < d) (fG : k.fits d stamped f G) (fH : k.fits d stamped f H) (w : k.way = .cast) {u : Vote} (says : Says X l u) (says' : Says X' l' u)
    (r : k.round2 d n l G H X y z) : z = y ∧ (∀ p, y p = u ∨ y p = none) ∧
      ∀ y' : Fin (d + 1) → Vote, (∀ j, ∃ q, y q = y' j) → k.round2 d (d + 1) l' G H X' y' y' := by
  obtain ⟨S, same, lead, h⟩ := (Link.round2_cast hd fG fH w says).1 r
  refine ⟨funext fun p => (h p).2, fun p => by rw [(h p).1]; split <;> simp, fun y' hy' => ?_⟩
  obtain ⟨m, hm⟩ := Classical.skolem.1 hy'
  exact (Link.round2_cast hd fG fH w says').2 ⟨fun j => S (m j), fun e _ _ => same e _ _, fun e _ => lead e _, fun j => ⟨by rw [← hm j]; exact (h _).1, rfl⟩⟩

/-- After a `conv` round only the leader can have something. -/
theorem conv_only {X : Sent n} (fk : k.fits d stamped f G) (w : k.way = .conv) (r : k.round2 d n l G H X y z) : y = only l (y l) ∧ z = only l (z l) := by
  obtain ⟨S, -, -, o⟩ := (Link.round2_conv fk w).1 r
  constructor <;> funext p <;> by_cases h : p = l <;> simp [only, h] <;> simp [o p h]
/-- If the small leader can take the same pair of votes as the large one, a `conv` round can be copied. -/
theorem conv_copy {X' : Sent (d + 1)} (fk : k.fits d stamped f G) (w : k.way = .conv) {S' : Fin (d + 1) → Bool} (ok : ∀ c, k.net.hear = some c → c * (d + 1) < d * count S') {u v : Vote}
    (h : G.gives d (d + 1) (X' S') u ∧ H.gives d (d + 1) (X' S') v) : k.round2 d (d + 1) l' G H X' (only l' u) (only l' v) :=
  (Link.round2_conv fk w).2 ⟨S', ok, by simpa [only] using h, fun p hp => by simp [only, hp]⟩

/-! ### After a `conv` round -/

/-- If only the leaders have something, and the same, and no votes are needed, then all votes written in an `all` round can be copied in any way. Two fields get the same. -/
theorem only_votes (hd : 0 < d) (fG : k.fits d stamped false G) (fH : k.fits d stamped false H) (w : k.way = .all) (gG : G.need = 0) (gH : H.need = 0) {u : Vote}
    (r : k.round2 d n l G H (heard (only l u)) y z) : z = y ∧ (∀ p, y p = u ∨ y p = none) ∧
      ∀ y' : Fin (d + 1) → Vote, (∀ j, ∃ q, y q = y' j) → k.round2 d (d + 1) l' G H (heard (only l' u)) y' y' := by
  have key : ∀ {n : Nat} (l : Fin n) (S : Fin n → Bool) (K : Guard), K.need = 0 → K.pred = .any → ∀ v, K.gives d n (heard (only l u) S) v ↔ v = if S l then u else none := fun l S K k0 kp v => by
    refine Guard.gives_said hd k0 kp fun v => ?_
    rw [heard, count_pos]
    constructor
    · rintro ⟨q, h⟩; by_cases e : q = l
      · subst e; simp [only] at h; simp [h.1, h.2]
      · simp [only, e] at h
    · intro h; refine ⟨l, ?_⟩; cases e : S l <;> simp_all [only]
  obtain ⟨S, ok, h⟩ := (Link.round2_all fG w).1 r
  simp only [key _ _ G gG (fG.1.2.1 gG), key _ _ H gH (fH.1.2.1 gH)] at h
  refine ⟨funext fun p => (h p).2.trans (h p).1.symm, fun p => by rw [(h p).1]; split <;> simp, fun y' hy' => ?_⟩
  obtain ⟨m, hm⟩ := Classical.skolem.1 hy'
  refine (Link.round2_all fG w).2 ⟨fun j q => S (m j) l || !(q == l'), ⟨fun c hc j => ?_, fun e i j => by simp only [ok.2 e (m i) (m j)]⟩, fun j => ?_⟩
  · refine (small (fG.1.2.2.2 c hc).1).2 (Nat.lt_of_lt_of_le (fG.1.2.2.2 c hc).1 ?_)
    have a := count_not fun q => q == l'; rw [count_eq] at a
    exact Nat.le_trans (by omega) (count_mono (P := fun q => !(q == l')) fun q hq => by simp_all)
  · simp only [key _ _ G gG (fG.1.2.1 gG), key _ _ H gH (fH.1.2.1 gH), beq_self_eq_true, Bool.not_true, Bool.or_false]
    rw [← hm j, (h _).1]; exact ⟨rfl, rfl⟩
/-- What the leader of the large system makes of its own vote, that of the small one can make too. -/
theorem only_one (hd : 0 < d) (fG : G.fits d false k.net) (fH : H.fits d false k.net) (gG : G.need = 0) (gH : H.need = 0) {u a b : Vote} {S : Fin n → Bool} (h : Pair d n G H (only l u) S a b) :
    ∃ S', (∀ c, k.net.hear = some c → c * (d + 1) < d * count S') ∧ Pair d (d + 1) G H (only l' u) S' a b := by
  have key : ∀ {n : Nat} (l : Fin n) (S : Fin n → Bool) (K : Guard), K.need = 0 → K.pred = .any → ∀ v, K.gives d n (heard (only l u) S) v ↔ v = if S l then u else none := fun l S K k0 kp v => by
    refine Guard.gives_said hd k0 kp fun v => ?_
    rw [heard, count_pos]
    constructor
    · rintro ⟨q, h⟩; by_cases e : q = l
      · subst e; simp [only] at h; simp [h.1, h.2]
      · simp [only, e] at h
    · intro h; refine ⟨l, ?_⟩; cases e : S l <;> simp_all [only]
  refine ⟨fun q => S l || !(q == l'), fun c hc => ?_, ?_⟩
  · refine (small (fG.2.2.2 c hc).1).2 (Nat.lt_of_lt_of_le (fG.2.2.2 c hc).1 ?_)
    have a := count_not fun q => q == l'; rw [count_eq] at a
    exact Nat.le_trans (by omega) (count_mono (P := fun q => !(q == l')) fun q hq => by simp_all)
  · simp only [Pair, key _ _ G gG (fG.2.1 gG), key _ _ H gH (fH.2.1 gH)] at h ⊢; simpa using h

/-! ### Inputs with timestamps -/

/-- Every large group can be replaced by a small one that is big enough for the same guards and promises and has the same latest value. -/
theorem latest_copy (hd : 0 < d) (hn : 0 < n) {a : Fin n → Bool} {τ : Fin n → Nat} {a' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat} (rep : Rep d true a τ a' τ') :
    ∃ F : (Fin n → Bool) → (Fin (d + 1) → Bool), ∀ S, (∀ c, c < d → c * n < d * count S → c * (d + 1) < d * count (F S)) ∧
      ∀ K : Guard, K.need < d → K.pred = .any → ∀ u, K.gives d n (latest a τ S) u → K.gives d (d + 1) (latest a' τ' (F S)) u := by
  have rep : ∀ w S, Latest a τ S w → ∃ S', Latest a' τ' S' w ∧ slot d n (count S) ≤ count S' := by simpa [Rep] using rep
  -- At most one value is the latest.
  have unique : ∀ {n : Nat} {a : Fin n → Bool} {τ : Fin n → Nat} {S v w}, Latest a τ S v → Latest a τ S w → v = w := fun {n a τ S v w} ⟨q, hq, e, h⟩ ⟨r, hr, e', h'⟩ => by
    have h1 := h r hr; have h2 := h' q hq
    rcases h1 with h1 | ⟨h1, h3⟩ <;> rcases h2 with h2 | ⟨h2, h4⟩ <;> try omega
    rw [e'] at h3; rw [e] at h4; cases v <;> cases w <;> simp at h3 h4 ⊢
  have val : ∀ {n : Nat} {a : Fin n → Bool} {τ : Fin n → Nat} {S w}, Latest a τ S w → ∀ v, latest a τ S v = if v = w then count S else 0 := fun {n a τ S w} h v => by
    by_cases e : v = w
    · subst e; simp [latest, h]
    · rw [latest, if_neg fun h' => e (unique h' h), if_neg e]
  have sum : ∀ {n : Nat} {a : Fin n → Bool} {τ : Fin n → Nat} {S w}, Latest a τ S w → latest a τ S false + latest a τ S true = count S := fun {n a τ S w} h => by
    rw [val h, val h]; cases w <;> simp
  have pos : ∀ {n : Nat} {a : Fin n → Bool} {τ : Fin n → Nat} {S w}, Latest a τ S w → 0 < count S := fun ⟨q, hq, _⟩ => count_pos.2 ⟨q, hq⟩
  -- A group of the right size for every large group.
  have each : ∀ S : Fin n → Bool, ∃ S' : Fin (d + 1) → Bool, (∀ c, c < d → c * n < d * count S → c * (d + 1) < d * count S') ∧
      ∀ K : Guard, K.need < d → K.pred = .any → ∀ u, K.gives d n (latest a τ S) u → K.gives d (d + 1) (latest a' τ' S') u := fun S => by
    by_cases h : ∃ w, Latest a τ S w
    · obtain ⟨w, h⟩ := h
      -- Cut the small group down to its share, but keep a machine with the latest value.
      obtain ⟨S₀, ⟨q, hq, e, top⟩, big⟩ := rep w S h
      have one := (slot_pos (d := d) hn hd).2 (pos h)
      obtain ⟨S', size, qS, sub⟩ := exists_between (P := fun j => j == q) (R := S₀) (k := slot d n (count S)) (fun j hj => by simp at hj; exact hj ▸ hq) (by rw [count_eq]; omega) big
      have h' : Latest a' τ' S' w := ⟨q, qS q (by simp), e, fun r hr => top r (sub r hr)⟩
      have al : ∀ K : Guard, K.need < d → K.pred = .any → ∀ v, K.allows d (d + 1) (latest a' τ' S') v ↔ K.allows d n (latest a τ S) v := fun K k p v => by
        rw [Guard.allows, Guard.allows, sum h, sum h', p, val h, val h', small k, size, lt_slot hn]
        refine and_congr_right fun _ => ?_
        by_cases e : v = w
        · simp only [if_pos e]; exact ⟨fun _ => pos h, fun _ => by omega⟩
        · simp only [if_neg e]
      refine ⟨S', fun c hc hS => (small hc).2 (size ▸ (lt_slot hn).2 hS), fun K k p u g => ?_⟩
      cases u with
      | none => exact fun v hv => g v ((al K k p v).1 hv)
      | some v => exact (al K k p v).2 g
    · -- Nobody is in the group.
      have empty : ∀ v, latest a τ S v = 0 := fun v => if_neg fun e => h ⟨v, e⟩
      have zero : count S = 0 := by
        refine count_zero.2 fun q => Bool.eq_false_iff.2 fun hq => h (latest_exists a τ hq)
      refine ⟨fun _ => false, fun c _ hS => by rw [zero] at hS; omega, fun K k p u g => ?_⟩
      have none_ : ∀ {n : Nat} (h : Bool → Nat), (∀ v, h v = 0) → ∀ v, ¬ K.allows d n h v := fun h e v al => by have := al.1; rw [e, e] at this; omega
      cases u with
      | none => exact none_ _ fun v => if_neg fun ⟨q, hq, _⟩ => nomatch hq
      | some v => exact absurd g (none_ _ empty v)
  exact Classical.skolem.1 each
end Machines
