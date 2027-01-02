import LFollow
/-! What a line can do in the small system: send a value to everybody, lose everything, or bring a wanted value. And lines that deliver nothing. -/
namespace Machines
variable {n d : Nat} {stamped f after : Bool} {k : Link} {G H : Guard} {l : Fin n} {l' : Fin (d + 1)} {y s g : Fin n → Vote} {s' : Fin (d + 1) → Vote} {w v : Bool}

/-! ### Sending a value to everybody -/

/-- A small machine that hears a group in which `w` occurs, nothing else occurs or the guard is `any`, and more than `d - 1` votes, takes `w`. -/
theorem Guard.fits.takes_value {h : Bool → Nat} (fG : G.fits d false k.net) (e : d ≤ h false + h true) (hw : 0 < h w) (o : h (!w) = 0 ∨ G.pred = .any) : G.gives d (d + 1) h (some w) := by
  have e : G.need * (d + 1) < d * (h false + h true) := (small fG.1).2 (Nat.lt_of_lt_of_le fG.1 e)
  rcases o with o | o
  · exact G.takes o e
  · exact ⟨e, by rw [o]; exact hw⟩
/-- One round: who hears `S` takes `w`. Then all have `w`, or only the leader if this was a `conv` round. -/
theorem round_sends {X : Sent (d + 1)} (fk : k.fits d stamped f G) (nc : k.way ≠ .cast) {S : Fin (d + 1) → Bool} (big : d ≤ count S) (h : G.gives d (d + 1) (X S) (some w)) :
    k.round d (d + 1) l' G X (if k.way == .conv then only l' (some w) else fun _ => some w) := by
  have ok : ∀ c, k.net.hear = some c → c * (d + 1) < d * count S := fun c hc => (small (fk.1.2.2.2 c hc).1).2 (Nat.lt_of_lt_of_le (fk.1.2.2.2 c hc).1 big)
  cases w' : k.way with
  | cast => exact absurd w' nc
  | all => exact Link.round_iff.2 ((Link.round2_all fk w').2 ⟨fun _ => S, ⟨fun c hc _ => ok c hc, fun _ _ _ => rfl⟩, fun _ => ⟨h, h⟩⟩)
  | conv => exact Link.round_iff.2 (conv_copy fk w' ok ⟨h, h⟩)
/-- The same for a `cast` round: it is enough that the leader says `w`. -/
theorem cast_sends {X : Sent (d + 1)} (hd : 0 < d) (fk : k.fits d stamped f G) (w' : k.way = .cast) (h : Says X l' (some w)) : k.round d (d + 1) l' G X fun _ => some w :=
  Link.round_iff.2 ((Link.round2_cast hd fk fk w' h).2 ⟨fun _ => true, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩)

theorem num_only {n : Nat} (l : Fin n) (w : Bool) : num (only l (some w)) (some w) = 1 := by
  rw [num, ← count_eq l]; exact count_congr fun i => by by_cases h : i = l <;> simp [only, h]
/-- Who has `w`: all, or after a `conv` round only the leader. -/
def allOr (after : Bool) (l' : Fin (d + 1)) (w : Bool) : Fin (d + 1) → Vote := if after then only l' (some w) else fun _ => some w
theorem round_on (hd : 0 < d) (fk : k.fits d stamped false G) (z : after = true → G.need = 0) : k.round d (d + 1) l' G (heard (allOr after l' w)) (allOr (k.way == .conv) l' w) := by
  by_cases c : k.way = .cast
  · have := cast_sends (w := w) (l' := l') (X := heard (allOr after l' w)) hd fk c (by
      have := says_heard (allOr after l' w) l'; cases after <;> simpa [allOr, only] using this)
    simpa [c, allOr] using this
  · refine round_sends fk c (S := fun _ => true) (by rw [count_true]; omega) ?_
    cases after with
    | false =>
      have e := num_const (n := d + 1) (some w)
      have o : num (fun _ : Fin (d + 1) => some w) (some !w) = 0 := num_zero.2 (by simp)
      have a : heard (allOr false l' w) (fun _ => true) = fun v => num (fun _ : Fin (d + 1) => some w) (some v) := by funext v; simp [heard, num, allOr]
      rw [a]; exact fk.1.takes_value (by cases w <;> omega) (by simp only [e]; omega) (.inl o)
    | true =>
      have a : heard (allOr true l' w) (fun _ => true) = fun v => num (only l' (some w)) (some v) := by funext v; simp [heard, num, allOr]
      have e := num_only l' w
      have o : num (only l' (some w)) (some !w) = 0 := num_zero.2 fun q => by by_cases e : q = l' <;> simp [only, e]
      rw [a]; refine Guard.takes o ?_
      rw [z rfl]; have : 0 < num (only l' (some w)) (some false) + num (only l' (some w)) (some true) := by cases w <;> omega
      simpa using Nat.mul_pos hd this
/-- If all have `w`, or after a `conv` round the leader has it, everybody can end with `w`. -/
theorem Line.sends_on (hd : 0 < d) (P : Line) (fP : P.fits d stamped false) (light : P.light after) (w : Bool) : P.run d (d + 1) l' (heard (allOr after l' w)) fun _ => some w := by
  induction P generalizing after with
  | last k G => have := round_on (l' := l') (w := w) hd fP.1 light; rwa [beq_eq_false_iff_ne.2 fP.2] at this
  | more k G rest ih => exact ⟨_, round_on hd fP.1 light.1, ih fP.2 light.2⟩
/-- If all have `w`, all can end with `w`. -/
theorem Line.const (hd : 0 < d) (P : Line) (fP : P.fits d stamped false) (light : P.light false) (w : Bool) : P.run d (d + 1) l' (heard fun _ => some w) fun _ => some w :=
  P.sends_on (after := false) hd fP light w
/-- The first round decides: what it brings to all (or to the leader), the line brings to all. -/
theorem Line.sends_first (hd : 0 < d) {X : Sent (d + 1)} (P : Line) (fP : P.fits d stamped f) (light : P.light false)
    (h : ∀ (k : Link) (G : Guard), k.fits d stamped f G → k.way = P.first → (P.stops = false → k.way ≠ .cast → G.pred ≠ .all) → k.round d (d + 1) l' G X (allOr (k.way == .conv) l' w)) : P.run d (d + 1) l' X fun _ => some w := by
  cases P with
  | last k G => have := h k G fP.1 rfl (by simp +contextual [stops]); rwa [beq_eq_false_iff_ne.2 fP.2] at this
  | more k G rest => exact ⟨_, h k G fP.1 rfl (by simp +contextual [stops]), rest.sends_on hd fP.2 light.2 w⟩

/-- **How a line brings `w` to everybody.** -/
theorem Line.sends (hd : 0 < d) (P : Line) (fP : P.fits d stamped false) (light : P.light false) (h : Sends P l' s' w) : P.run d (d + 1) l' (heard s') fun _ => some w := by
  refine P.sends_first hd fP light fun k G fk e o => ?_
  by_cases c : k.way = .cast
  · have := cast_sends (l' := l') hd fk c (h.1 (e ▸ c) ▸ says_heard s' l'); simpa [c, allOr] using this
  rcases h.2 with big | ⟨ns, ⟨j, hj⟩, few⟩
  · -- All hear just the machines with `w`.
    have all : heard s' (fun q => s' q == some w) w = num s' (some w) := count_congr fun q => Bool.and_self _
    refine round_sends fk c (S := fun q => s' q == some w) big (fk.1.takes_value ?_ ?_ (.inl (count_zero.2 fun q => by by_cases e : s' q = some w <;> simp [e])))
    · have := all; cases w <;> omega
    · rw [all]; omega
  · -- All hear everybody.
    have p := fk.1.any (o ns c)
    have sum := num_sum s'
    refine round_sends fk c (S := fun _ => true) (by rw [count_true]; omega) (fk.1.takes_value (h := heard s' fun _ => true) ?_ (num_pos.2 ⟨j, hj⟩) (.inr p))
    show d ≤ num s' (some false) + num s' (some true); omega

/-- From inputs that are mostly `w`, with the right leader, every line that is light brings `w` to everybody. -/
theorem Line.sends_inputs (hd : 0 < d) {x' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat} (P : Line) (fP : P.fits d stamped true) (light : P.light false) (h : Mostly d stamped x' τ' w) :
    ∃ l', P.run d (d + 1) l' (inputs stamped x' τ') fun _ => some w := by
  obtain ⟨S, big, hw, ho⟩ := h
  obtain ⟨q, hq⟩ : ∃ q, x' q = w := by
    have : 0 < inputs stamped x' τ' S w := by omega
    cases stamped with
    | false => obtain ⟨q, h⟩ := count_pos.1 this; exact ⟨q, by simpa using (Bool.and_eq_true_iff.1 h).2⟩
    | true =>
      simp only [inputs, if_true, latest] at this; split at this
      next h => obtain ⟨q, -, e, -⟩ := h; exact ⟨q, e⟩
      next => exact absurd this (Nat.lt_irrefl 0)
  refine ⟨q, P.sends_first hd fP light fun k G fk _ _ => ?_⟩
  by_cases c : k.way = .cast
  · have := cast_sends (l' := q) hd fk c (hq ▸ says_inputs stamped x' τ' q); simpa [c, allOr] using this
  · refine round_sends fk c big (G.takes ho ((small fk.1.1).2 (Nat.lt_of_lt_of_le fk.1.1 ?_)))
    cases w <;> simp at ho <;> omega

/-! ### Losing everything -/

/-- From both values, a line that stops can lose everything. -/
theorem Line.loses (hd : 0 < d) (P : Line) (fP : P.fits d stamped false) (st : P.stops = true) (m : Mixed s') : P.run d (d + 1) l' (heard s') fun _ => none := by
  -- Under `all`, everybody hears everybody.
  have quiet : ∀ {k : Link} {G : Guard} {s' : Fin (d + 1) → Vote}, k.fits d stamped false G → G.pred = .all → Mixed s' → k.round d (d + 1) l' G (heard s') fun _ => none := fun {k G s'} fk p m => by
    refine ⟨_, fk.hear_all (Nat.succ_pos d), fun j => ?_⟩
    have nc : k.way ≠ .cast := fun c => by have := fk.1.2.1 (fk.2.1 c).1; simp [p] at this
    split
    · rfl
    · rw [Link.counts_all nc]; intro v al; have := al.2; rw [p] at this; exact absurd this (Nat.ne_of_gt (num_pos.2 (m _)))
  induction P generalizing s' with
  | last k G => exact quiet fP.1 (by simp [stops] at st; exact st.2) m
  | more k G rest ih =>
    by_cases p : G.pred = .all
    · exact ⟨_, quiet fP.1 p m, rest.blank fP.2 (Nat.succ_pos d)⟩
    · have st : k.way = .all ∧ rest.stops = true := by simp [stops, p] at st; exact st.2
      obtain ⟨z', r, m' | e⟩ := round_mixed hd fP.1.1 m
      · exact ⟨z', (Link.round_plain fP.1 st.1).2 r, ih fP.2 st.2 m'⟩
      · cases (funext e : z' = fun _ => none); exact ⟨_, (Link.round_plain fP.1 st.1).2 r, rest.blank fP.2 (Nat.succ_pos d)⟩

/-- One round of `Line.rests`. -/
theorem round_rests (hd : 0 < d) (hn : 0 < n) (fk : k.fits d stamped false G) (s1 : Single s) (r : k.round d n l G (heard s) y) {q : Fin n} (hq : y q = none) (hc : k.way = .conv → q = l)
    (h : slot d n (num s none) ≤ num s' none) (c : k.way = .cast → s l = none → s' l' = none) : k.round d (d + 1) l' G (heard s') fun _ => none := by
  cases w : k.way with
  | all => exact (Link.round_plain fk w).2 (round_rest hn fk.1 s1 ((Link.round_plain fk w).1 r) hq h)
  | cast =>
    obtain ⟨S, same, lead, e⟩ := (Link.round2_cast hd fk fk w (says_heard s l)).1 (Link.round_iff.1 r)
    have e := (e q).1; rw [hq] at e
    refine Link.round_iff.2 ((Link.round2_cast hd fk fk w (says_heard s' l')).2 ⟨fun _ => S q, fun _ _ _ => rfl, fun e _ => lead e q, fun _ => ⟨?_, rfl⟩⟩)
    cases hS : S q
    · rfl
    · rw [hS] at e; exact (c w e.symm).symm
  | conv =>
    obtain rfl := hc w
    obtain ⟨S, ok, ⟨hS, -⟩, -⟩ := (Link.round2_conv fk w).1 (Link.round_iff.1 r)
    obtain ⟨S', ok', h'⟩ := round_rest (w := ⟨k.net.hear, false⟩) hn fk.1 s1 (y := fun _ => y q) ⟨fun _ => S, ⟨fun c hc _ => ok c hc, nofun⟩, fun _ => hS⟩ (p := q) hq h
    have := Link.round_iff.2 (conv_copy (l' := l') (X' := heard s') (G := G) (H := G) fk w (fun c hc => ok'.1 c hc 0) ⟨h' 0, h' 0⟩)
    rwa [only_none] at this
/-- If at most one value was sent and some large machine ends with nothing, then a small system with its share of blanks can lose everything.
If the line starts with a `cast` round and the large leader is blank, the small one must be too. -/
theorem Line.rests (hd : 0 < d) (hn : 0 < n) (P : Line) (fP : P.fits d stamped false) (s1 : Single s) (r : P.run d n l (heard s) g) {p : Fin n} (hp : g p = none)
    (h : slot d n (num s none) ≤ num s' none) (c : P.first = .cast → s l = none → s' l' = none) : P.run d (d + 1) l' (heard s') fun _ => none := by
  induction P generalizing s s' with
  | last k G => exact round_rests hd hn fP.1 s1 r hp (fun e => absurd e fP.2) h c
  | more k G rest ih =>
    obtain ⟨y, r, t⟩ := r
    by_cases e : ∃ q, y q = none ∧ (k.way = .conv → q = l)
    · obtain ⟨q, hq, hc⟩ := e; exact ⟨_, round_rests hd hn fP.1 s1 r hq hc h c, rest.blank fP.2 (Nat.succ_pos d)⟩
    have yl : y l ≠ none := fun h => e ⟨l, h, fun _ => rfl⟩
    obtain ⟨y', r'⟩ := Link.round_total (l := l') fP.1 (Nat.succ_pos d) (heard s')
    obtain ⟨v, hv⟩ := s1
    refine ⟨y', r', ih fP.2 ⟨v, fun q hq => ?_⟩ t ?_ fun _ h => absurd h yl⟩
    · obtain ⟨q, hq⟩ := Link.round_values r hq; exact hv q hq
    · by_cases w : k.way = .conv
      · -- All but the small leader are blank, and that is enough.
        have o := (conv_only fP.1 w (Link.round_iff.1 r')).1
        refine Nat.le_trans (slot_le hn (num_le _ _)) ?_
        have a := count_not fun q => q == l'; rw [count_eq] at a
        exact Nat.le_trans (by omega) (count_mono (P := fun q => !(q == l')) fun q hq => by simp at hq; rw [o]; simp [only, hq])
      · rw [num_zero.2 fun q hq => e ⟨q, hq, fun h => absurd h w⟩, slot_zero hn]; exact Nat.zero_le _

/-! ### Bringing a wanted value -/

/-- One round of `Line.arrives`. -/
theorem round_arrives (hd : 0 < d) (hn : 0 < n) (fk : k.fits d stamped false G) (r : k.round d n l G (heard s) y) {q : Fin n} (hq : y q = some v)
    (hv : ∃ j, s' j = some v) (h : slot d n (count fun q => supports (some (.last k.net G)) v (s q)) ≤ count fun j => supports (some (.last k.net G)) v (s' j)) (c : k.way = .cast → s' l' = some v) :
    k.round d (d + 1) l' G (heard s') (allOr (k.way == .conv) l' v) := by
  cases w : k.way with
  | all => exact (Link.round_plain fk w).2 (round_fire fk.1 hv (Nat.lt_of_lt_of_le (round_support hn ((Link.round_plain fk w).1 r) hq) h))
  | cast => exact cast_sends hd fk w (c w ▸ says_heard s' l')
  | conv =>
    obtain ⟨S, ok, ⟨hS, -⟩, -⟩ := (Link.round2_conv fk w).1 (Link.round_iff.1 r)
    have yl : y l = some v := by
      rw [(conv_only fk w (Link.round_iff.1 r)).1] at hq; by_cases e : q = l
      · simpa [only, e] using hq
      · simp [only, e] at hq
    have big := round_support (w := ⟨k.net.hear, false⟩) (K := G) hn (x := s) (y := fun _ => y l) ⟨fun _ => S, ⟨fun c hc _ => ok c hc, nofun⟩, fun _ => hS⟩ (p := l) yl
    obtain ⟨S', ok', h'⟩ := round_fire (w := ⟨k.net.hear, false⟩) fk.1 hv (Nat.lt_of_lt_of_le big h)
    exact Link.round_iff.2 (conv_copy (l' := l') (X' := heard s') (G := G) (H := G) fk w (fun c hc => ok'.1 c hc 0) ⟨h' 0, h' 0⟩)
/-- If some large machine ends with `v`, then `v` was sent, and every small field with a `v` and enough help for it leads to `v` as well. If the line starts with a `cast` round, the small leader must have it. -/
theorem Line.arrives (hd : 0 < d) (hn : 0 < n) (P : Line) (fP : P.fits d stamped false) (light : P.light false) (r : P.run d n l (heard s) g) {p : Fin n} (hp : g p = some v)
    (hv : ∃ j, s' j = some v) (h : slot d n (count fun q => helps (some P) v (s q)) ≤ count fun j => helps (some P) v (s' j)) (c : P.first = .cast → s' l' = some v) :
    P.run d (d + 1) l' (heard s') fun _ => some v := by
  cases P with
  | last k G => have := round_arrives (l' := l') hd hn fP.1 r hp hv h c; rwa [beq_eq_false_iff_ne.2 fP.2] at this
  | more k G rest => obtain ⟨y, r, t⟩ := r; obtain ⟨q, hq⟩ := rest.values t hp; exact ⟨_, round_arrives hd hn fP.1 r hq hv h c, rest.sends_on hd fP.2 light.2 v⟩
/-- If a line that starts with a `cast` round delivers `v`, the leader had sent it. -/
theorem Line.cast_first (hd : 0 < d) (P : Line) (fP : P.fits d stamped false) (c : P.first = .cast) (r : P.run d n l (heard s) g) {p : Fin n} (hp : g p = some v) : s l = some v := by
  have key : ∀ {k : Link} {G : Guard} {y : Fin n → Vote} {q : Fin n}, k.fits d stamped false G → k.way = .cast → k.round d n l G (heard s) y → y q = some v → s l = some v := fun {k G y q} fk w r e => by
    have := (cast_votes (l' := (0 : Fin (d + 1))) hd fk fk w (says_heard s l) (says_heard (fun _ => s l) 0) (Link.round_iff.1 r)).2.1 q
    rw [e] at this; exact (this.resolve_right nofun).symm
  cases P with
  | last k G => exact key fP.1 c r hp
  | more k G rest => obtain ⟨z, r, t⟩ := r; obtain ⟨q, hq⟩ := rest.values t hp; exact key fP.1 c r hq

/-! ### Lines that deliver nothing -/

/-- With at least `d` machines, a line with a positive share right after a `conv` round delivers nothing. This holds for any messages `X`, but if the line itself comes after a `conv` round, only the leader sends. -/
theorem Line.dead (hn : d ≤ n) (P : Line) (nl : ¬ P.light after) {X : Sent n} (hX : after = true → ∃ u, X = heard (only l u)) (r : P.run d n l X g) : g = fun _ => none := by
  -- One vote is not more than a positive share.
  have few : ∀ {k : Link} {G : Guard} {X : Sent n} {y : Fin n → Vote}, (∃ u, X = heard (only l u)) → G.need ≠ 0 → k.round d n l G X y → y = fun _ => none := fun {k G X y} hX need r => by
    obtain ⟨u, rfl⟩ := hX
    obtain ⟨S, -, h⟩ := r
    refine funext fun p => Option.eq_none_iff_forall_ne_some.2 fun v e => ?_
    have h := h p; split at h
    · rw [h] at e; cases e
    rw [e] at h
    have one : heard (only l u) (k.counts l (S p)) false + heard (only l u) (k.counts l (S p)) true ≤ 1 := by
      have a := num_sum (only l u)
      have b := count_not fun q => q == l; rw [count_eq] at b
      have c : count (fun q => !(q == l)) ≤ num (only l u) none := count_mono fun q hq => by simp at hq; simp [only, hq]
      have := heard_le (only l u) (k.counts l (S p)) false; have := heard_le (only l u) (k.counts l (S p)) true; omega
    have h1 := h.1
    have h2 : d * (heard (only l u) (k.counts l (S p)) false + heard (only l u) (k.counts l (S p)) true) ≤ d * 1 := Nat.mul_le_mul_left d one
    have h3 : 1 * n ≤ G.need * n := Nat.mul_le_mul_right n (Nat.pos_of_ne_zero need)
    omega
  induction P generalizing after X with
  | last k G =>
    have ⟨a, z⟩ : after = true ∧ G.need ≠ 0 := by simpa [light] using nl
    exact few (hX a) z r
  | more k G rest ih =>
    obtain ⟨y, r, t⟩ := r
    by_cases z : after = true → G.need = 0
    · refine ih (after := k.way == .conv) (fun l => nl ⟨z, l⟩) (fun w => ⟨y l, congrArg heard (funext fun p => ?_)⟩) t
      obtain ⟨S, -, h⟩ := r
      by_cases e : p = l
      · simp [only, e]
      · have := h p; rw [if_pos ⟨by simpa using w, e⟩] at this; simp [only, e, this]
    · have ⟨a, z⟩ : after = true ∧ G.need ≠ 0 := by simpa using z
      obtain rfl := few (hX a) z r
      exact rest.blank_only t
end Machines
