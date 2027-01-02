import LHold
/-! Following the large system from field to field, and along a line. -/
namespace Machines
variable {n d : Nat} {stamped f after : Bool} {k : Link} {G H : Guard} {l : Fin n} {l' l₀ : Fin (d + 1)} {y s g : Fin n → Vote} {s' : Fin (d + 1) → Vote}
  {B : Prop} {M : Fin (d + 1) → Prop} {R Q : Fin (d + 1) → (Fin (d + 1) → Vote) → Prop}

/-! ### `Holds` -/

theorem Holds.mono (h : Holds B M after l l₀ s R) (m0 : M l₀) (le : ∀ l' s', M l' → R l' s' → Q l' s') : Holds B M after l l₀ s Q :=
  h.imp (fun h l' m => ⟨fun s' f => le _ _ m ((h l' m).1 s' f), fun b e => le _ _ m ((h l' m).2 b e)⟩)
    (.imp (.imp_right fun h s' v => le _ _ m0 (h s' v)) (.imp_right fun ⟨u, e, h⟩ => ⟨u, e, le _ _ m0 h⟩))
/-- It is enough to get every field made of votes that occur. -/
theorem Holds.of_votes (m0 : M l₀) (h : ∀ l', M l' → ∀ s' : Fin (d + 1) → Vote, (∀ j, ∃ q, s q = s' j) → R l' s') : Holds B M after l l₀ s R := by
  rcases mixed_or_single s with m | s1
  · refine .inl fun l' hl => ⟨fun s' f => h l' hl s' fun j => ?_, fun _ ⟨q, e⟩ => h l' hl _ fun _ => ⟨q, e⟩⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (f j); exact hv ▸ m v
  · exact .inr (.inl ⟨s1, h l₀ m0⟩)
theorem single_of {u : Vote} (h : ∀ p, y p = u ∨ y p = none) : Single y := by
  rcases u with _ | u
  · exact ⟨true, fun q => by rcases h q with h | h <;> simp [h]⟩
  · exact ⟨!u, fun q => by rcases h q with h | h <;> simp [h]⟩
/-- Everybody can end with a vote that occurs. -/
theorem Holds.hit (h : Holds True M false l l₀ s R) (m0 : M l₀) {p : Fin n} {u : Vote} (hp : s p = u) : R l₀ fun _ => u := by
  rcases h with h | ⟨-, h⟩ | ⟨e, -⟩
  · rcases u with _ | u
    · exact (h l₀ m0).2 trivial ⟨p, hp⟩
    · exact (h l₀ m0).1 _ nofun
  · exact h _ fun _ => ⟨p, hp⟩
  · cases e
theorem only_none (l : Fin n) : only l none = fun _ => none := funext fun p => by simp [only]

/-- **From field to field.** Whatever the round, the small system can follow. -/
theorem hold_step (hd : 0 < d) (hn : 0 < n) (fk : k.fits d stamped false G) (m0 : M l₀) (h : Holds B M after l l₀ s R) (light : after = true → G.need = 0)
    (r : k.round d n l G (heard s) y) (more : B ∨ ∃ p, y p ≠ none) : Holds B M (k.way == .conv) l l₀ y fun l' y' => ∃ s', R l' s' ∧ k.round d (d + 1) l' G (heard s') y' := by
  have r2 := Link.round_iff.1 r
  have blank : ∀ {l' : Fin (d + 1)}, k.round d (d + 1) l' G (heard fun _ => none) fun _ => none := Link.round_blank fk (Nat.succ_pos d)
  cases w : k.way with
  | all =>
    rcases h with h | ⟨s1, h⟩ | ⟨a, u, rfl, h⟩
    · by_cases fs : Filled s
      · refine .of_votes m0 fun l' hl y' hy => ?_
        obtain ⟨s', rich, -⟩ := rich_at hd hn s l' true
        exact ⟨s', (h l' hl).1 s' rich.1, all_votes hd hn fk w (rich.exact hn fs) r hy⟩
      · rcases fk.1.any_or_all with p | p
        · refine .inl fun l' hl => ⟨fun y' fy => ?_, fun b _ => ⟨_, (h l' hl).2 b (by simpa [Filled] using fs), blank⟩⟩
          obtain ⟨s', rich, -⟩ := rich_at hd hn s l' true
          exact ⟨s', (h l' hl).1 s' rich.1, all_filled fk w p rich.1 rich.2.1 fy⟩
        · refine .of_votes m0 fun l' hl y' hy => ?_
          obtain ⟨s', rich, -⟩ := rich_at hd hn s l' true
          exact ⟨s', (h l' hl).1 s' rich.1, all_votes_rich hd hn fk w p rich r hy⟩
    · obtain ⟨m, ex, -⟩ := sample_at hd hn s1 l l₀
      obtain ⟨v, hv⟩ := s1
      exact .inr (.inl ⟨⟨v, fun q e => by obtain ⟨q, e⟩ := Link.round_values r e; exact hv q e⟩, fun y' hy => ⟨_, h _ fun j => ⟨m j, rfl⟩, all_votes hd hn fk w ex r hy⟩⟩)
    · obtain ⟨-, e, c⟩ := only_votes (l' := l₀) hd fk fk w (light a) (light a) r2
      exact .inr (.inl ⟨single_of e, fun y' hy => ⟨_, h, Link.round_iff.2 (c y' hy)⟩⟩)
  | cast =>
    -- The small leader gets the vote of the large one.
    have go : ∀ s', s' l₀ = s l → R l₀ s' → Holds B M (Way.cast == .conv) l l₀ y fun l' y' => ∃ s', R l' s' ∧ k.round d (d + 1) l' G (heard s') y' := fun s' e hs => by
      obtain ⟨-, o, c⟩ := cast_votes hd fk fk w (says_heard s l) (e ▸ says_heard s' l₀) r2
      exact .inr (.inl ⟨single_of o, fun y' hy => ⟨s', hs, Link.round_iff.2 (c y' hy)⟩⟩)
    rcases h with h | ⟨s1, h⟩ | ⟨a, u, rfl, h⟩
    · rcases e : s l with _ | v
      · obtain ⟨-, o, -⟩ := cast_votes (l' := l₀) hd fk fk w (says_heard s l) (says_heard (fun _ => s l) l₀) r2
        have b : B := more.resolve_right fun ⟨p, hp⟩ => hp (by have := o p; simp_all)
        exact go (fun _ => none) e.symm ((h l₀ m0).2 b ⟨l, e⟩)
      · obtain ⟨s', rich, e'⟩ := rich_at hd hn s l₀ v
        exact go s' (e'.trans e.symm) ((h l₀ m0).1 s' rich.1)
    · obtain ⟨m, -, e⟩ := sample_at hd hn s1 l l₀
      exact go _ (congrArg s e) (h _ fun j => ⟨m j, rfl⟩)
    · exact go _ (by simp [only]) h
  | conv =>
    have ⟨o, _⟩ := conv_only fk w r2
    have go : ∀ s', R l₀ s' → (∃ S', (∀ c, k.net.hear = some c → c * (d + 1) < d * count S') ∧ G.gives d (d + 1) (heard s' S') (y l)) →
        Holds B M (Way.conv == .conv) l l₀ y fun l' y' => ∃ s', R l' s' ∧ k.round d (d + 1) l' G (heard s') y' := fun s' hs ⟨S', ok, h⟩ =>
      .inr (.inr ⟨rfl, y l, o, s', hs, Link.round_iff.2 (conv_copy fk w ok ⟨h, h⟩)⟩)
    obtain ⟨S, ok, ⟨hS, -⟩, -⟩ := (Link.round2_conv fk w).1 r2
    have same : G.le G ∨ G.le G := .inl ⟨Nat.le_refl _, .inr (.inl rfl)⟩
    have exact_ : ∀ s', Exact s s' → R l₀ s' → _ := fun s' ex hs => go s' hs ((copy_one hd hn fk.1 fk.1 same ex ok ⟨hS, hS⟩).imp fun _ h => ⟨h.1, h.2.1⟩)
    rcases h with h | ⟨s1, h⟩ | ⟨a, u, rfl, h⟩
    · obtain ⟨s', rich, -⟩ := rich_at hd hn s l₀ true
      have hs := (h l₀ m0).1 s' rich.1
      by_cases fs : Filled s
      · exact exact_ s' (rich.exact hn fs) hs
      by_cases e : y l = none
      · have b : B := more.resolve_right fun ⟨p, hp⟩ => hp (by rw [o, e, only_none])
        exact .inr (.inr ⟨rfl, none, by rw [o, e], _, (h l₀ m0).2 b (by simpa [Filled] using fs), by rw [only_none]; exact blank⟩)
      · exact go s' hs (rich_one hd hn fk.1 rich ok e hS)
    · obtain ⟨m, ex, -⟩ := sample_at hd hn s1 l l₀
      exact exact_ _ ex (h _ fun j => ⟨m j, rfl⟩)
    · exact go _ h ((only_one hd fk.1 fk.1 (light a) (light a) ⟨hS, hS⟩).imp fun _ h => ⟨h.1, h.2.1⟩)

/-- The first round after a given small field. In a `cast` round only the leader's vote matters. A rich field will do if something is written. -/
theorem hold_begin (hd : 0 < d) (hn : 0 < n) (fk : k.fits d stamped false G) (r : k.round d n l G (heard s) y)
    (start : (k.way = .cast ∧ s' l' = s l) ∨ (k.way ≠ .cast ∧ (Exact s s' ∨ (Rich s s' ∧ ¬ B ∧ ∃ p, y p ≠ none)))) :
    Holds B (· = l') (k.way == .conv) l l' y fun l'' y' => l'' = l' ∧ k.round d (d + 1) l' G (heard s') y' := by
  have r2 := Link.round_iff.1 r
  rcases start with ⟨w, e⟩ | ⟨w, start⟩
  · obtain ⟨-, o, c⟩ := cast_votes hd fk fk w (says_heard s l) (e ▸ says_heard s' l') r2
    exact .inr (.inl ⟨single_of o, fun y' hy => ⟨rfl, Link.round_iff.2 (c y' hy)⟩⟩)
  cases w' : k.way with
  | cast => exact absurd w' w
  | all =>
    rcases start with ex | ⟨rich, nb, -⟩
    · exact .of_votes rfl fun _ hl y' hy => ⟨hl, all_votes hd hn fk w' ex r hy⟩
    · rcases fk.1.any_or_all with p | p
      · exact .inl fun _ hl => ⟨fun y' fy => ⟨hl, all_filled fk w' p rich.1 rich.2.1 fy⟩, fun b => absurd b nb⟩
      · exact .of_votes rfl fun _ hl y' hy => ⟨hl, all_votes_rich hd hn fk w' p rich r hy⟩
  | conv =>
    have ⟨o, _⟩ := conv_only fk w' r2
    obtain ⟨S, ok, ⟨hS, -⟩, -⟩ := (Link.round2_conv fk w').1 r2
    obtain ⟨S', ok', h'⟩ : ∃ S', (∀ c, k.net.hear = some c → c * (d + 1) < d * count S') ∧ G.gives d (d + 1) (heard s' S') (y l) := by
      rcases start with ex | ⟨rich, -, p, hp⟩
      · exact (copy_one hd hn fk.1 fk.1 (.inl ⟨Nat.le_refl _, .inr (.inl rfl)⟩) ex ok ⟨hS, hS⟩).imp fun _ h => ⟨h.1, h.2.1⟩
      · exact rich_one hd hn fk.1 rich ok (fun e => hp (by rw [o, e, only_none])) hS
    exact .inr (.inr ⟨rfl, y l, o, rfl, Link.round_iff.2 (conv_copy fk w' ok' ⟨h', h'⟩)⟩)

/-! ### Lines in general -/

theorem Line.values (P : Line) (r : P.run d n l (heard s) g) {p : Fin n} {v : Bool} (h : g p = some v) : ∃ q, s q = some v := by
  induction P generalizing s with
  | last _ _ => exact Link.round_values r h
  | more _ _ _ ih => obtain ⟨z, r, t⟩ := r; obtain ⟨q, hq⟩ := ih t; exact Link.round_values r hq
theorem Line.total (P : Line) (fP : P.fits d stamped f) (hn : 0 < n) (X : Sent n) : ∃ g, P.run d n l X g := by
  induction P generalizing f X with
  | last _ _ => exact Link.round_total fP.1 hn X
  | more _ _ _ ih => obtain ⟨z, r⟩ := Link.round_total fP.1 hn X; obtain ⟨g, t⟩ := ih fP.2 (heard z); exact ⟨g, z, r, t⟩
/-- Blanks lead only to blanks. -/
theorem Line.blank_only (P : Line) (r : P.run d n l (heard fun _ => none) g) : g = fun _ => none :=
  funext fun p => Option.eq_none_iff_forall_ne_some.2 fun v e => by obtain ⟨q, hq⟩ := P.values r e; cases hq
theorem Line.blank (P : Line) (fP : P.fits d stamped f) (hn : 0 < n) : P.run d n l (heard fun _ => none) fun _ => none := by
  obtain ⟨g, r⟩ := P.total fP hn (heard fun _ => none); rwa [P.blank_only r] at r

/-! ### Following along a line -/

/-- **Along a line the small system can follow.** -/
theorem Line.follows (hd : 0 < d) (hn : 0 < n) (P : Line) (fP : P.fits d stamped false) (light : P.light after) (m0 : M l₀) (h : Holds B M after l l₀ s R)
    (r : P.run d n l (heard s) g) (more : B ∨ ∃ p, g p ≠ none) : Holds B M false l l₀ g fun l' g' => ∃ s', R l' s' ∧ P.run d (d + 1) l' (heard s') g' := by
  induction P generalizing after s R with
  | last k G => have := hold_step hd hn fP.1 m0 h light r more; rwa [beq_eq_false_iff_ne.2 fP.2] at this
  | more k G rest ih =>
    obtain ⟨z, r, t⟩ := r
    have := hold_step hd hn fP.1 m0 h light.1 r (more.imp_right fun ⟨p, hp⟩ => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hp; obtain ⟨q, hq⟩ := rest.values t hv; exact ⟨q, by simp [hq]⟩)
    exact (ih fP.2 light.2 this t).mono m0 fun _ _ _ ⟨z', ⟨s', hs, r'⟩, t'⟩ => ⟨s', hs, z', r', t'⟩
/-- The same from a given small field. -/
theorem Line.begins (hd : 0 < d) (hn : 0 < n) (P : Line) (fP : P.fits d stamped false) (light : P.light false) (r : P.run d n l (heard s) g) (more : B ∨ ∃ p, g p ≠ none)
    (start : (P.first = .cast ∧ s' l' = s l) ∨ (P.first ≠ .cast ∧ (Exact s s' ∨ (Rich s s' ∧ ¬ B)))) :
    Holds B (· = l') false l l' g fun l'' g' => l'' = l' ∧ P.run d (d + 1) l' (heard s') g' := by
  cases P with
  | last k G =>
    have := hold_begin (B := B) hd hn fP.1 r (start.imp_right (.imp_right (.imp_right fun h => ⟨h.1, h.2, more.resolve_left h.2⟩)))
    rwa [beq_eq_false_iff_ne.2 fP.2] at this
  | more k G rest =>
    obtain ⟨z, r, t⟩ := r
    have more' : B ∨ ∃ p, z p ≠ none := more.imp_right fun ⟨p, hp⟩ => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hp; obtain ⟨q, hq⟩ := rest.values t hv; exact ⟨q, by simp [hq]⟩
    have := hold_begin (B := B) hd hn fP.1 r (start.imp_right (.imp_right (.imp_right fun h => ⟨h.1, h.2, more'.resolve_left h.2⟩)))
    refine (rest.follows (M := (· = l')) hd hn fP.2 light.2 rfl this t more).mono rfl fun l'' g' _ h => ?_
    obtain ⟨z', ⟨e, r'⟩, t'⟩ := h; subst e; exact ⟨rfl, z', r', t'⟩
end Machines
