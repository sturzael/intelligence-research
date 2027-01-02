import LLine
import LKeep
/-! From good fields after the fork to the end of the phase. -/
namespace Machines
variable {n d : Nat} {stamped : Bool} {t : Nat} {x : Fin n → Bool} {τ : Fin n → Nat} {x' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat} {l : Fin n} {l' l₀ : Fin (d + 1)}
  {a b : Option Line} {y z i c : Fin n → Vote} {y' z' : Fin (d + 1) → Vote} {u : Vote} {B : Prop} {M : Fin (d + 1) → Prop} {R : Fin (d + 1) → (Fin (d + 1) → Vote) → Prop}

/-- What can be reached as new inputs is enough to keep up. -/
theorem Holds.keep (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (m0 : M l₀) (h : Holds B M false l l₀ i R) :
    ∃ i', R l₀ i' ∧ Keeps d stamped t x τ x' τ' i i' := by
  rcases h with h | ⟨-, h⟩ | ⟨e, -⟩
  · obtain ⟨i', k, f, -⟩ := keep_filled (stamped := stamped) hd hn old old' i; exact ⟨i', (h l₀ m0).1 i' f, k⟩
  · obtain ⟨m, k, -⟩ := keep_sample hd hn rep old old' i (fun _ => true) ⟨0, hn⟩ rfl; exact ⟨_, h _ fun j => ⟨m j, rfl⟩, k⟩
  · cases e

/-- The input side keeps up from any good `y'`. -/
theorem LGood.done (hd : 0 < d) (hn : 0 < n) (fa : ∀ P, a = some P → P.fits d stamped false) (la : ∀ P, a = some P → P.light false)
    (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (r : ltail d n l a y i) (g : LGood stamped t x τ x' τ' l l' a y i y') :
    ∃ i', ltail d (d + 1) l' a y' i' ∧ Keeps d stamped t x τ x' τ' i i' := by
  cases a with
  | none => cases r; exact ⟨y', rfl, g⟩
  | some P =>
    have fP := fa P rfl; have lP := la P rfl
    have quiet : (∀ p, i p = none) → P.run d (d + 1) l' (heard y') (fun _ => none) → ∃ i', ltail d (d + 1) l' (some P) y' i' ∧ Keeps d stamped t x τ x' τ' i i' :=
      fun e r => ⟨_, r, by rw [funext e]; exact keeps_blank rep⟩
    have go : ∀ B : Prop, Holds B (· = l') false l l' i (fun l'' g' => l'' = l' ∧ P.run d (d + 1) l' (heard y') g') → ∃ i', ltail d (d + 1) l' (some P) y' i' ∧ Keeps d stamped t x τ x' τ' i i' := fun B h => by
      obtain ⟨i', ⟨-, r⟩, k⟩ := Holds.keep (M := (· = l')) hd hn rep old old' rfl h; exact ⟨i', r, k⟩
    rcases g with ⟨e, o⟩ | ⟨c, e⟩ | ⟨nc, ex | ⟨rich, w⟩⟩
    · exact quiet o (by rw [funext e]; exact P.blank fP (Nat.succ_pos d))
    · exact go True (P.begins hd hn fP lP r (.inl trivial) (.inl ⟨c, e⟩))
    · exact go True (P.begins hd hn fP lP r (.inl trivial) (.inr ⟨nc, .inl ex⟩))
    · by_cases w' : ∃ p, i p ≠ none
      · exact go False (P.begins hd hn fP lP r (.inr w') (.inr ⟨nc, .inr ⟨rich, id⟩⟩))
      · exact quiet (by simpa using w') (P.loses hd fP (w.resolve_left w') rich.2.1)

/-- The decision side ends with `u` again from any good `z'`. -/
theorem Ready.done (hd : 0 < d) (hn : 0 < n) (fb : ∀ P, b = some P → P.fits d stamped false) (lb : ∀ P, b = some P → P.light false)
    (r : ltail d n l b z c) {p : Fin n} (hp : c p = u) (g : Ready l l' b z u z') : ∃ c', ltail d (d + 1) l' b z' c' ∧ Hits c' u := by
  cases b with
  | none => exact ⟨z', rfl, g⟩
  | some P =>
    have fP := fb P rfl; have lP := lb P rfl
    have all : P.run d (d + 1) l' (heard z') (fun _ => u) → ∃ c', ltail d (d + 1) l' (some P) z' c' ∧ Hits c' u := fun r => ⟨_, r, 0, rfl, fun _ => rfl⟩
    have go : Holds True (· = l') false l l' c (fun l'' g' => l'' = l' ∧ P.run d (d + 1) l' (heard z') g') → ∃ c', ltail d (d + 1) l' (some P) z' c' ∧ Hits c' u := fun h => all (Holds.hit (M := (· = l')) h rfl hp).2
    rcases g with ⟨rfl, e⟩ | ⟨e, h⟩ | ⟨nc, ex | ⟨rfl, st, m⟩ | ⟨rfl, s1, h⟩ | ⟨v, rfl, hv, h⟩⟩
    · exact all (by rw [funext e]; exact P.blank fP (Nat.succ_pos d))
    · exact go (P.begins hd hn fP lP r (.inl trivial) (.inl ⟨e, h⟩))
    · exact go (P.begins hd hn fP lP r (.inl trivial) (.inr ⟨nc, .inl ex⟩))
    · exact all (P.loses hd fP st m)
    · exact all (P.rests hd hn fP s1 r hp h fun e => absurd e nc)
    · exact all (P.arrives hd hn fP lP r hp hv h fun e => absurd e nc)

/-- From a snare the small system can trap itself. -/
theorem Snare.done (hd : 0 < d) (fa : ∀ P, a = some P → P.fits d stamped false) (fb : ∀ P, b = some P → P.fits d stamped false) (la : ∀ P, a = some P → P.light false) (lb : ∀ P, b = some P → P.light false)
    (old' : ∀ j, τ' j ≤ t) (g : Snare l' a b y' z') : ∃ i' c', ltail d (d + 1) l' a y' i' ∧ ltail d (d + 1) l' b z' c' ∧ Trap d stamped t x' τ' i' c' := by
  have total : ∃ i', ltail d (d + 1) l' a y' i' := by
    cases a with
    | none => exact ⟨y', rfl⟩
    | some P => exact P.total (fa P rfl) (Nat.succ_pos d) _
  rcases g with ⟨rfl, m⟩ | ⟨w, ha, hb⟩
  · obtain ⟨i', r⟩ := total; exact ⟨i', z', r, rfl, .inl m⟩
  obtain ⟨i', r, e⟩ : ∃ i', ltail d (d + 1) l' a y' i' ∧ d ≤ num i' (some w) := by
    cases a with
    | none => exact ⟨y', rfl, ha⟩
    | some P => exact ⟨_, P.sends hd (fa P rfl) (la P rfl) ha, by rw [num_const]; omega⟩
  obtain ⟨c', q, h⟩ : ∃ c', ltail d (d + 1) l' b z' c' ∧ ∃ j, c' j = some (!w) := by
    cases b with
    | none => exact ⟨z', rfl, hb⟩
    | some P => exact ⟨_, P.sends hd (fb P rfl) (lb P rfl) hb, 0, rfl⟩
  exact ⟨i', c', r, q, .inr ⟨!w, h, by rw [Bool.not_not]; exact mostly_written hd old' e⟩⟩

/-- **What a good turn at the fork gives for the whole phase.** -/
theorem Turn.follows {Av : Vote → Vote → Prop} (hd : 0 < d) (hn : 0 < n) (fa : ∀ P, a = some P → P.fits d stamped false) (fb : ∀ P, b = some P → P.fits d stamped false)
    (la : ∀ P, a = some P → P.light false) (lb : ∀ P, b = some P → P.light false) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t)
    (ra : ltail d n l a y i) (rb : ltail d n l b z c) {p : Fin n} (hp : c p = u) (h : Turn stamped t x τ x' τ' M Av l a b y z i u)
    {out : Fin (d + 1) → (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop}
    (back : ∀ l' y' z' i' c', M l' → (∀ j, Av (y' j) (z' j)) → ltail d (d + 1) l' a y' i' → ltail d (d + 1) l' b z' c' → out l' i' c') : Follows stamped t x τ x' τ' out i u := by
  obtain ⟨l', m, y', z', av, ⟨g, h⟩ | g⟩ := h
  · obtain ⟨i', r, k⟩ := g.done hd hn fa la rep old old' ra
    obtain ⟨c', q, h⟩ := h.done hd hn fb lb rb hp
    exact ⟨l', i', c', back _ _ _ _ _ m av r q, .inl ⟨k, h⟩⟩
  · obtain ⟨i', c', r, q, h⟩ := g.done (x' := x') (stamped := stamped) hd fa fb la lb old'
    exact ⟨l', i', c', back _ _ _ _ _ m av r q, .inr h⟩
end Machines
