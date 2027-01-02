import LFork
/-! What the small system can do in the round that fills two fields, depending on what it sends. -/
namespace Machines
variable {n d : Nat} {stamped f : Bool} {t : Nat} {x : Fin n → Bool} {τ : Fin n → Nat} {x' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat} {l : Fin n} {l₀ : Fin (d + 1)}
  {k : Link} {G H : Guard} {a b : Option Line} {s y z i : Fin n → Vote} {s' : Fin (d + 1) → Vote} {u : Vote} {S : Fin n → Fin n → Bool}

/-- Some pairs of votes are available to every small machine, whoever of `M` leads, and they allow a good turn. `real l' y' z'`: the small system can write `y'` and `z'` with the leader `l'`. -/
def Deal (stamped : Bool) (t : Nat) (x : Fin n → Bool) (τ : Fin n → Nat) (x' : Fin (d + 1) → Bool) (τ' : Fin (d + 1) → Nat)
    (real : Fin (d + 1) → (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop) (l : Fin n) (a b : Option Line) (y z i : Fin n → Vote) (u : Vote) : Prop :=
  ∃ (M : Fin (d + 1) → Prop) (Av : Vote → Vote → Prop), (∀ l' y' z', M l' → (∀ j, Av (y' j) (z' j)) → real l' y' z') ∧ Turn stamped t x τ x' τ' M Av l a b y z i u
variable {real : Fin (d + 1) → (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop}

/-- The pairs that some large machine can take are loosely ordered, like the guards. -/
theorem loose_of {X : Sent n} {Y : Fin n → Fin n → Bool} (le : G.le H ∨ H.le G) : Loose fun u v => ∃ q, G.gives d n (X (Y q)) u ∧ H.gives d n (X (Y q)) v := by
  refine le.imp (fun le => ⟨fun u v ⟨q, h⟩ => ⟨q, le.allows h.2, h.2⟩, fun u ⟨q, h⟩ => ?_⟩) fun le => ⟨fun u v ⟨q, h⟩ => ⟨q, h.1, le.allows h.1⟩, fun u ⟨q, h⟩ => ?_⟩
  · rcases u with _ | v
    · rfl
    · exact absurd (le.allows h.2) (h.1 v)
  · rcases u with _ | v
    · rfl
    · exact absurd (le.allows h.1) (h.2 v)

/-- **Where everything can be copied, whoever leads.** -/
theorem deal_copies (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) {X : Sent n} (le : G.le H ∨ H.le G)
    (h : ∀ p, G.gives d n (X (S p)) (y p) ∧ H.gives d n (X (S p)) (z p)) (cp : ∀ l' y' z', (∀ j, ∃ q, G.gives d n (X (S q)) (y' j) ∧ H.gives d n (X (S q)) (z' j)) → real l' y' z')
    (r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast) (F : Facts l a b y z i u) : Deal stamped t x τ x' τ' real l a b y z i u := by
  refine ⟨fun _ => True, fun u v => ∃ q, G.gives d n (X (S q)) u ∧ H.gives d n (X (S q)) v, fun l' y' z' _ => cp l' y' z', ?_⟩
  cases a with
  | none => exact direct_copies (l₀ := 0) hd hn rep old old' trivial (fun q => ⟨q, h q⟩) (loose_of le) (fun Q e => r7 (.inl rfl) Q (.inr e)) F
  | some P => exact turn_copies hd hn rep (fun q => ⟨q, h q⟩) (loose_of le) (fun e => r7 (.inr e) P (.inl rfl)) F
/-- **Where only one value is left.** Then the small leader is given. -/
theorem deal_single (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) {Av : Vote → Vote → Prop} (sy : Single y) (sz : Single z) (av : ∀ q, Av (y q) (z q)) (lo : Loose Av)
    (no : ∀ v, ¬ Av (some (!v)) (some v)) (cp : ∀ y' z', (∀ j, Av (y' j) (z' j)) → real l₀ y' z')
    (r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast) (F : Facts l a b y z i u) : Deal stamped t x τ x' τ' real l a b y z i u := by
  refine ⟨(· = l₀), Av, fun l' y' z' e h => e ▸ cp y' z' h, ?_⟩
  cases a with
  | none => exact direct_copies (l₀ := l₀) hd hn rep old old' rfl av lo (fun Q e => r7 (.inl rfl) Q (.inr e)) F
  | some P =>
    by_cases bc : P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast
    · obtain ⟨c, Q, rfl, c'⟩ := bc; exact turn_cast rfl (av l) c c'
    · exact turn_nested hd hn rfl av sy sz ((lo.part no).imp (fun pt => blank_part fun {q v} h => pt _ _ (h ▸ av q)) fun pt => blank_part fun {q v} h => pt _ _ (h ▸ av q)) bc
        (fun e => r7 (.inr e) P (.inl rfl)) F.direct

/-- Nobody decides, and everybody can write any value without deciding. -/
theorem deal_quiet (hd : 0 < d) (hn : 0 < n) (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (cp : ∀ l' y', Filled y' → real l' y' fun _ => none) (w : (∃ p, i p ≠ none) ∨ Filled y) (F : Facts l a b y z i none) :
    Deal stamped t x τ x' τ' real l a b y z i none := by
  refine ⟨fun _ => True, fun u v => u ≠ none ∧ v = none, fun l' y' z' _ h => by rw [funext fun j => (h j).2]; exact cp l' y' fun j => (h j).1, ?_⟩
  cases a with
  | none =>
    obtain ⟨y', k', fill, -⟩ := keep_filled (stamped := stamped) hd hn old old' y
    exact ⟨0, trivial, y', fun _ => none, fun j => ⟨fill j, rfl⟩, .inl ⟨k', .blank⟩⟩
  | some P => exact turn_quiet hd hn (fun _ => ⟨nofun, rfl⟩) w (F.lead_in P rfl)
/-- Nothing is written in `y`, and everybody can do that and have `u` in `z`. -/
theorem deal_idle (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (cp : real l₀ (fun _ => none) fun _ => u) (o : ∀ p, i p = none) (F : Facts l a b y z i u) : Deal stamped t x τ x' τ' real l a b y z i u :=
  ⟨(· = l₀), fun v w => v = none ∧ w = u, fun l' y' z' e h => by rw [e, funext fun j => (h j).1, funext fun j => (h j).2]; exact cp,
    turn_idle hn rep rfl ⟨rfl, rfl⟩ o (fun e => F.input e ▸ o) F.lead_out⟩
/-- Everybody can write one value and decide the other. -/
theorem deal_cross {v : Bool} (cp : real l₀ (fun _ => some (!v)) fun _ => some v) : Deal stamped t x τ x' τ' real l a b y z i u :=
  ⟨(· = l₀), fun u w => u = some (!v) ∧ w = some v, fun l' y' z' e h => by rw [e, funext fun j => (h j).1, funext fun j => (h j).2]; exact cp, turn_cross rfl ⟨rfl, rfl⟩⟩

/-! ### An `all` round -/

/-- In the corner, where copying can fail: all hear the same few votes, and one of the two fields stays blank. -/
theorem deal_corner (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (fG : G.fits d f k.net) (fH : H.fits d f k.net) (ex : Exact s s') (ok : Net.ok d n k.net S)
    (h : ∀ p, Pair d n G H s (S p) (y p) (z p)) {r : Fin n} (co : Corner d n k.net G H s (S r)) (F : Facts l a b y z i u) :
    Deal stamped t x τ x' τ' (fun _ y' z' => Machines.round2 d (d + 1) k.net G H s' y' z') l a b y z i u := by
  obtain ⟨same, free, both, one, needs⟩ := co
  have mix : Mixed s' := fun v => share_pos hd hn (ex.2 (some v)) (num_pos.1 (Nat.lt_of_lt_of_le (both v) (heard_le s _ v)))
  have e : 1 < num s' (some false) + num s' (some true) := by have := num_pos.2 (mix false); have := num_pos.2 (mix true); omega
  have hS : ∀ p, S p = S r := fun p => ok.2 same p r
  have all : ∀ {y' z'}, (∀ j, Pair d (d + 1) G H s' (fun _ => true) (y' j) (z' j)) → Machines.round2 d (d + 1) k.net G H s' y' z' := fun h => round2_all fG h
  -- A guard that needs a vote writes nothing in the large system.
  have quiet : ∀ {K : Guard} {p v}, K.need = 1 → K.gives d n (heard s (S p)) (some v) → False := fun {K p v} k g => by
    have := (lt_slot hn).2 (hS p ▸ g.1); omega
  rcases needs with ⟨g, j⟩ | ⟨g, j⟩
  · have pG := fG.2.1 g
    have hz : ∀ p, z p = none := fun p => Option.eq_none_iff_forall_ne_some.2 fun v e => quiet j (e ▸ (h p).2)
    have fy : Filled y := fun p e => by
      have := (h p).1; rw [e, hS p] at this
      exact this true ⟨by rw [g]; simpa using Nat.mul_pos hd (Nat.lt_of_lt_of_le (both true) (Nat.le_add_left _ _)), by rw [pG]; exact both true⟩
    obtain rfl : u = none := Option.eq_none_iff_forall_ne_some.2 fun v e => by obtain ⟨q, hq⟩ := F.value v e; rw [hz q] at hq; cases hq
    have k1 := (G.gives_two fG.1 mix (by omega)).1 pG
    have k2 := H.gives_two fH.1 mix (by omega)
    match pH : H.pred with
    | .any => exact deal_cross (l₀ := 0) (v := true) (all fun _ => ⟨k1 _, k2.1 pH _⟩)
    | .min => exact deal_cross (l₀ := 0) (v := false) (all fun _ => ⟨k1 _, k2.2.1 pH⟩)
    | .all => exact deal_quiet hd hn old old' (fun _ y' f => all fun j => ⟨by obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (f j); rw [hv]; exact k1 v, k2.2.2 pH⟩) (.inr fy) F
    | .most => simp [Guard.need, pH] at j; omega
  · have pH := fH.2.1 j
    have o := F.none_in fun p => Option.eq_none_iff_forall_ne_some.2 fun v e => quiet g (e ▸ (h p).1)
    cases u with
    | none => exact deal_idle (l₀ := 0) hn rep (round2_silent free) o F
    | some v =>
      -- All hear one machine, which has `v`.
      refine deal_idle (l₀ := 0) hn rep ?_ o F
      have hv := num_pos.2 (mix v)
      obtain ⟨T, hT, -⟩ := hear s' (if v then ⟨0, 1, 0⟩ else ⟨1, 0, 0⟩) (by cases v <;> simp <;> omega) (by cases v <;> simp <;> omega) (by cases v <;> simp)
      refine ⟨fun _ => T, ⟨by simp [free], fun _ _ _ => rfl⟩, fun _ => ?_⟩
      rw [hT]
      refine ⟨fun w al => ?_, ?_⟩
      · have := (small fG.1).1 al.1; rw [g] at this; cases v <;> simp at this
      · cases v <;> simp [Guard.gives, Guard.allows, j, pH, hd]

/-- From an exact copy. -/
theorem deal_exact (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (fG : G.fits d f k.net) (fH : H.fits d f k.net) (le : G.le H ∨ H.le G)
    (ex : Exact s s') (ok : Net.ok d n k.net S) (h : ∀ p, Pair d n G H s (S p) (y p) (z p))
    (r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast) (F : Facts l a b y z i u) :
    Deal stamped t x τ x' τ' (fun _ y' z' => Machines.round2 d (d + 1) k.net G H s' y' z') l a b y z i u := by
  by_cases co : ∃ r, Corner d n k.net G H s (S r)
  · obtain ⟨r, co⟩ := co; exact deal_corner hd hn rep old old' fG fH ex ok h co F
  · exact deal_copies hd hn rep old old' le h (fun _ y' z' e => (copy hd hn fG fH le ex ok (not_exists.1 co)).pairs e) r7 F

/-- From a field with zeros, ones and blanks, where the small system can send every field without blanks, or nothing at all. -/
theorem deal_free (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (fG : G.fits d false k.net) (fH : H.fits d false k.net) (le : G.le H ∨ H.le G)
    (ok : Net.ok d n k.net S) (h : ∀ p, Pair d n G H s (S p) (y p) (z p)) (hr : ∀ l' s' y' z', Filled s' ∨ (∀ j, s' j = none) → Machines.round2 d (d + 1) k.net G H s' y' z' → real l' y' z')
    (r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast) (F : Facts l a b y z i u) : Deal stamped t x τ x' τ' real l a b y z i u := by
  by_cases idle : u = none ∧ ∀ p, i p = none
  · obtain ⟨rfl, o⟩ := idle
    refine deal_idle (l₀ := 0) hn rep (hr _ (fun _ => none) _ _ (.inr fun _ => rfl) ⟨_, fG.hear_all (Nat.succ_pos d), fun _ => ?_⟩) o F
    have : ∀ (K : Guard) v, ¬ K.allows d (d + 1) (heard (fun _ : Fin (d + 1) => none) fun _ => true) v := fun K v a => by
      have := a.pos; rw [heard, count_zero.2 (by simp)] at this; exact Nat.lt_irrefl 0 this
    exact ⟨this G, this H⟩
  have w : u = none → ∃ p, i p ≠ none := fun e => Classical.not_forall.1 fun o => idle ⟨e, o⟩
  obtain ⟨s', rich, -⟩ := rich_at hd hn s 0 true
  have hr : ∀ l' y' z', Machines.round2 d (d + 1) k.net G H s' y' z' → real l' y' z' := fun l' y' z' => hr l' s' y' z' (.inl rich.1)
  have all : ∀ {l' y' z'}, (∀ j, (y' j = none ↔ G.pred = .all) ∧ (z' j = none ↔ H.pred = .all)) → real l' y' z' := fun {l' y' z'} h =>
    hr _ _ _ (rich_round fG fH rich.1 rich.2.1 (fun _ => none) (fun _ _ _ => rfl) (fun j _ => h j) nofun)
  rcases fG.any_or_all with pG | pG <;> rcases fH.any_or_all with pH | pH
  · exact deal_cross (l₀ := 0) (v := true) (all fun _ => by simp [pG, pH])
  · -- `any`, then `all`: whoever takes a value in `z` takes the same in `y`.
    have le := le.resolve_right (by simp [Guard.le, pG, pH])
    have key : ∀ {r v}, z r = some v → y r = some v ∧ H.need < num s' (some v) := fun {r v} e => by
      have := h r; rw [Pair, e] at this; exact follows_all hn rich.2.2 pH le this.1 this.2
    cases u with
    | none => exact deal_quiet hd hn old old' (fun _ y' f => all fun j => by simp [pG, pH, f j]) (.inl (w rfl)) F
    | some v =>
      obtain ⟨q, hq⟩ := F.value v rfl
      by_cases sm : k.net.same = true
      · have hz : ∀ r, z r = some v := fun r => by have := h r; rw [Pair, ok.2 sm r q] at this; exact hq ▸ Guard.all_unique pH (h q).2 this.2
        refine ⟨fun _ => True, fun u w => u = some v ∧ w = some v, fun l' y' z' _ e => hr _ _ _ (rich_round fG fH rich.1 rich.2.1 (fun _ => some v) (fun _ _ _ => rfl) nofun fun j _ e' => ?_),
          turn_const (l₀ := 0) hd hn rep old old' trivial ⟨rfl, rfl⟩ (fun r => (key (hz r)).1) hz fun _ => rfl⟩
        cases e'; exact ⟨(e j).1, (e j).2, Nat.lt_of_le_of_lt le.1 (key hq).2, (key hq).2, .inr pH⟩
      · refine ⟨fun _ => True, fun u w => (u ≠ none ∧ w = none) ∨ ∃ v, u = some v ∧ w = some v ∧ ∃ q, z q = some v, fun l' y' z' _ e => hr _ _ _ (rich_round fG fH rich.1 rich.2.1 z' (fun h => absurd h sm) (fun j e' => ?_) fun j v e' => ?_),
          turn_any_all hd hn old old' (fun _ => .inl ⟨nofun, rfl⟩) (fun q v e => .inr ⟨v, rfl, rfl, q, e⟩) (fun _ _ e => (key e).1) r7 F⟩
        · rcases e j with e | ⟨v, -, e, -⟩
          · simp [pG, pH, e.1, e']
          · rw [e] at e'; cases e'
        · rcases e j with e | ⟨v', e1, e2, q, e3⟩
          · rw [e.2] at e'; cases e'
          · rw [e'] at e2; cases e2; exact ⟨e1, e', Nat.lt_of_le_of_lt le.1 (key e3).2, (key e3).2, .inr pH⟩
  · -- `all`, then `any`: whoever takes a value in `y` takes the same in `z`.
    have le := le.resolve_left (by simp [Guard.le, pG, pH])
    have key : ∀ {r v}, y r = some v → z r = some v ∧ G.need < num s' (some v) := fun {r v} e => by
      have := h r; rw [Pair, e] at this; exact follows_all hn rich.2.2 pG le this.2 this.1
    by_cases sil : ∀ q, y q = none
    · cases u with
      | none => exact absurd ⟨rfl, F.none_in sil⟩ idle
      | some v => exact deal_idle (l₀ := 0) hn rep (all fun _ => by simp [pG, pH]) (F.none_in sil) F
    obtain ⟨q, hq⟩ := Classical.not_forall.1 sil
    by_cases sm : k.net.same = true
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hq
      have hy : ∀ r, y r = some v := fun r => by have := h r; rw [Pair, ok.2 sm r q] at this; exact hv ▸ Guard.all_unique pG (h q).1 this.1
      refine ⟨fun _ => True, fun u w => u = some v ∧ w = some v, fun l' y' z' _ e => hr _ _ _ (rich_round fG fH rich.1 rich.2.1 (fun _ => some v) (fun _ _ _ => rfl) nofun fun j _ e' => ?_),
        turn_const (l₀ := 0) hd hn rep old old' trivial ⟨rfl, rfl⟩ hy (fun r => (key (hy r)).1) fun e => ?_⟩
      · cases e'; exact ⟨(e j).1, (e j).2, (key hv).2, Nat.lt_of_le_of_lt le.1 (key hv).2, .inl pG⟩
      · obtain ⟨r, hr⟩ := F.direct e; rw [← hr]; exact (key (hy r)).1
    · refine ⟨fun _ => True, fun u w => (u = none ∧ w ≠ none) ∨ ∃ v, u = some v ∧ w = some v ∧ ∃ q, y q = some v, fun l' y' z' _ e => hr _ _ _ (rich_round fG fH rich.1 rich.2.1 y' (fun h => absurd h sm) (fun j e' => ?_) fun j v e' => ?_),
        turn_all_any hd hn rep old old' (fun _ => .inl ⟨rfl, nofun⟩) (fun q v e => .inr ⟨v, rfl, rfl, q, e⟩) (fun _ _ e => (key e).1) r7 ⟨q, hq⟩ w F⟩
      · rcases e j with e | ⟨v, e, -⟩
        · simp [pG, pH, e.2, e']
        · rw [e] at e'; cases e'
      · rcases e j with e | ⟨v', e1, e2, q, e3⟩
        · rw [e.1] at e'; cases e'
        · rw [e'] at e1; cases e1; exact ⟨e', e2, (key e3).2, Nat.lt_of_le_of_lt le.1 (key e3).2, .inl pG⟩
  · exact deal_copies hd hn rep old old' le h (fun l' y' z' e => hr _ _ _ ((copy_all hd hn fG fH pG pH rich ok).pairs e)) r7 F
end Machines
