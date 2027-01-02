import LTurn
/-! The turns at the fork, put together: when every pair of the large system can be copied (`turn_copies`), and when the field sent there has zeros, ones and blanks (`turn_any_all`, `turn_all_any`). -/
namespace Machines
variable {n d : Nat} {stamped : Bool} {t : Nat} {x : Fin n → Bool} {τ : Fin n → Nat} {x' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat} {l : Fin n} {l₀ : Fin (d + 1)}
  {a b : Option Line} {P : Line} {y z i c : Fin n → Vote} {u : Vote} {v w : Bool} {M : Fin (d + 1) → Prop} {Av : Vote → Vote → Prop}

/-- What the large run says about the two fields after the fork. -/
structure Facts (l : Fin n) (a b : Option Line) (y z i : Fin n → Vote) (u : Vote) : Prop where
  none_in : (∀ q, y q = none) → ∀ p, i p = none
  lead_in : ∀ P, a = some P → P.first = .cast → (∃ p, i p ≠ none) → y l ≠ none
  value : ∀ v, u = some v → ∃ q, z q = some v
  lead_out : ∀ Q, b = some Q → Q.first = .cast → ∀ v, u = some v → z l = some v
  direct : b = none → ∃ q, z q = u
  input : a = none → i = y
theorem facts (hd : 0 < d) (fa : ∀ P, a = some P → P.fits d stamped false) (fb : ∀ P, b = some P → P.fits d stamped false)
    (ra : ltail d n l a y i) (rb : ltail d n l b z c) {p : Fin n} (hp : c p = u) : Facts l a b y z i u where
  none_in h := by
    cases a with
    | none => cases ra; exact h
    | some P => rw [funext h] at ra; exact fun p => by rw [P.blank_only ra]
  lead_in P e c := by
    subst e; rintro ⟨p, hp⟩; obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hp; rw [P.cast_first hd (fa P rfl) c ra hv]; nofun
  value v e := by
    subst e; cases b with
    | none => cases rb; exact ⟨p, hp⟩
    | some Q => exact Q.values rb hp
  lead_out Q e c v e' := by subst e e'; exact Q.cast_first hd (fb Q rfl) c rb hp
  direct e := by subst e; cases rb; exact ⟨p, hp⟩
  input e := by subst e; exact ra

/-- One guard is looser than the other. Where the stricter one writes `v`, both can write `v`, and where the looser one writes nothing, neither does the other. -/
def Loose (Av : Vote → Vote → Prop) : Prop :=
  ((∀ u v, Av u (some v) → Av (some v) (some v)) ∧ ∀ u, Av none u → u = none) ∨ ((∀ u v, Av (some v) u → Av (some v) (some v)) ∧ ∀ u, Av u none → u = none)
/-- If no machine can write `!v` in `y` and `v` in `z`, one field is a part of the other. -/
theorem Loose.part (lo : Loose Av) (no : ∀ v, ¬ Av (some (!v)) (some v)) : (∀ u v, Av u (some v) → u = some v) ∨ ∀ u v, Av (some v) u → u = some v := by
  refine lo.imp (fun h u v a => ?_) fun h u v a => ?_
  · rcases u with _ | u
    · exact absurd (h.2 _ a) nofun
    · by_cases e : u = v
      · rw [e]
      · exact absurd (by rw [Bool.eq_not.2 e] at a; exact a) (no v)
  · rcases u with _ | u
    · exact absurd (h.2 _ a) nofun
    · by_cases e : u = v
      · rw [e]
      · refine absurd ?_ (no u); rw [Bool.eq_not.2 e, Bool.not_not]; rwa [Bool.eq_not.2 e] at a

/-- A part of a field is blank wherever the field is. -/
theorem blank_part {y z : Fin n → Vote} (h : ∀ {q v}, z q = some v → y q = some v) (q : Fin n) (hq : y q = none) : z q = none :=
  Option.eq_none_iff_forall_ne_some.2 fun v e => by rw [h e] at hq; cases hq

/-- **Where copying works and the input side is a line.** -/
theorem turn_copies (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (av : ∀ q, Av (y q) (z q)) (lo : Loose Av) (r7 : b = none → P.first ≠ .cast)
    (F : Facts l (some P) b y z i u) : Turn stamped t x τ x' τ' (fun _ => True) Av l (some P) b y z i u := by
  have hw := F.lead_in P rfl
  by_cases cr : ∃ v, Av (some (!v)) (some v)
  · obtain ⟨v, h⟩ := cr; exact turn_cross (l₀ := 0) trivial h
  by_cases bc : P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast
  · obtain ⟨c, Q, rfl, c'⟩ := bc; exact turn_cast (l₀ := 0) trivial (av l) c c'
  by_cases di : ∀ v, Av (some v) (some v)
  · refine turn_diag hd hn bc di fun v e => ⟨F.value v e, fun q hq hy => cr ⟨v, by have := av q; rwa [hq, hy] at this⟩⟩
  have part := lo.part (not_exists.1 cr)
  rcases part with pt | pt
  · -- `z` is a part of `y`, so it has at most one value.
    have vv : ∀ {q v}, z q = some v → Av (some v) (some v) := fun {q v} h => by have := av q; rw [h] at this; rwa [pt _ _ this] at this
    have yz : ∀ {q v}, z q = some v → y q = some v := fun {q v} h => pt _ _ (h ▸ av q)
    have sz : Single z := (mixed_or_single z).resolve_left fun m => di fun v => by obtain ⟨q, hq⟩ := m v; exact vv hq
    rcases (mixed_or_single y).symm with sy | my
    · exact turn_nested (l₀ := 0) hd hn trivial av sy sz (.inl (blank_part yz)) bc r7 F.direct
    -- `v` is the value that `z` may have.
    obtain ⟨v, one, hv⟩ : ∃ v, (∀ q, z q ≠ some (!v)) ∧ ((∃ q, z q ≠ none) → ∃ q, z q = some v) := by
      obtain ⟨w, hw⟩ := sz
      refine ⟨!w, by simpa using hw, fun ⟨q, hq⟩ => ⟨q, (vote_cases hq w).resolve_left (hw q)⟩⟩
    have av' : Av (some (!v)) none := by
      obtain ⟨q, hq⟩ := my (!v)
      have := av q; rw [hq] at this
      rcases value_or_blank (one q) with e | e
      · rw [yz e] at hq; cases v <;> cases hq
      · rwa [e] at this
    cases u with
    | some v' =>
      obtain ⟨q, hq⟩ := F.value v' rfl
      obtain rfl : v' = v := Classical.byContradiction fun h => one q (by rw [hq, Bool.eq_not.2 h])
      exact turn_fill hd hn bc (vv hq) av' one ⟨q, hq⟩ (fun q h e => by rw [yz h] at e; cases v' <;> cases e) (fun Q h e => F.lead_out Q h e v' rfl) hw
    | none =>
      by_cases w : (∃ p, i p ≠ none) ∨ Filled y
      · by_cases q : Av (some v) none
        · exact turn_quiet hd hn ((Bool.forall_bool' v).2 ⟨q, av'⟩) w hw
        · have too : ∀ r, z r = none → y r ≠ some v := fun r h e => q (by have := av r; rwa [h, e] at this)
          obtain ⟨r, hr⟩ := my v
          have : z r = some v := (value_or_blank (one r)).resolve_right fun h => too r h hr
          exact turn_follow hd hn bc (vv this) av' one too w hw
      · simp only [not_or, not_exists, Decidable.not_not, Filled, Classical.not_forall] at w
        obtain ⟨o, q, hq⟩ := w
        refine turn_idle (l₀ := 0) hn rep trivial ?_ o nofun fun _ _ _ _ e => nomatch e
        have := av q; rw [hq] at this
        rcases e : z q with _ | v'
        · rwa [e] at this
        · rw [yz e] at hq; cases hq
  · -- `y` is a part of `z`, so it has at most one value.
    have vv : ∀ {q v}, y q = some v → Av (some v) (some v) := fun {q v} h => by have := av q; rw [h] at this; rwa [pt _ _ this] at this
    have yz : ∀ {q v}, y q = some v → z q = some v := fun {q v} h => pt _ _ (h ▸ av q)
    have sy : Single y := (mixed_or_single y).resolve_left fun m => di fun v => by obtain ⟨q, hq⟩ := m v; exact vv hq
    rcases (mixed_or_single z).symm with sz | mz
    · exact turn_nested (l₀ := 0) hd hn trivial av sy sz (.inr (blank_part yz)) bc r7 F.direct
    by_cases sil : ∀ q, y q = none
    · -- Nothing is written.
      have o := F.none_in sil
      have nz : ∀ q, Av none (z q) := fun q => by have := av q; rwa [sil q] at this
      by_cases e : ∃ q, z q = u
      · obtain ⟨q, rfl⟩ := e; exact turn_idle (l₀ := 0) hn rep trivial (nz q) o nofun fun Q h e v e' => F.lead_out Q h e v e'
      · -- Somebody ends undecided though nobody is blank in `z`. Copy `z`.
        cases u with
        | some v => exact absurd (F.value v rfl) e
        | none =>
          have fz : Filled z := fun q h => e ⟨q, h⟩
          obtain ⟨z', rich, -⟩ := rich_at hd hn z 0 true
          obtain ⟨l', hl⟩ := find_leader (l := l) rich.2.1 (fz l)
          refine ⟨l', trivial, fun _ => none, z', fun j => ?_, .inl ⟨.inl ⟨fun _ => rfl, o⟩, ?_⟩⟩
          · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (rich.1 j); obtain ⟨q, hq⟩ := mz v; rw [hv, ← hq]; exact nz q
          · cases b with
            | none => exact absurd (F.direct rfl) e
            | some Q =>
              by_cases c : Q.first = .cast
              · exact .inr (.inl ⟨c, hl⟩)
              · exact .inr (.inr ⟨c, .inl (rich.exact hn fz)⟩)
    · obtain ⟨p, hp⟩ := Classical.not_forall.1 sil
      obtain ⟨w, hw'⟩ := Option.ne_none_iff_exists'.1 hp
      have one : ∀ q, y q ≠ some (!w) := by
        obtain ⟨v, hv⟩ := sy
        have : v ≠ w := fun e => hv p (e ▸ hw')
        rw [← Bool.eq_not.2 this]; exact hv
      obtain ⟨q, hq⟩ := mz (!w)
      have yq : y q = none := (value_or_blank (one q)).resolve_left fun e => by rw [yz e] at hq; cases w <;> cases hq
      refine turn_two hd hn bc (vv hw') (by have := av q; rwa [yq, hq] at this) one hw' yq (fun _ h => yz h) F.value F.lead_out fun _ => ?_
      by_cases e : ∃ r, z r = some w ∧ y r = none
      · obtain ⟨r, h1, h2⟩ := e; exact .inl (by have := av r; rwa [h1, h2] at this)
      · exact .inr fun r h => (value_or_blank (one r)).resolve_right fun h' => e ⟨r, h, h'⟩

/-! ### The fork writes the inputs itself -/

/-- If no side goes on with a `cast` round, it does not matter who leads. -/
theorem Turn.any_leader (r7 : ∀ Q, b = some Q → Q.first ≠ .cast) (m0 : M l₀) (h : Turn stamped t x τ x' τ' (fun _ => True) Av l none b y z i u) : Turn stamped t x τ x' τ' M Av l none b y z i u := by
  obtain ⟨l', -, y', z', av, h⟩ := h
  refine ⟨l₀, m0, y', z', av, h.imp (fun ⟨g, r⟩ => ⟨g, ?_⟩) (.imp_right fun ⟨w, g, r⟩ => ⟨w, g, ?_⟩)⟩
  · cases b with
    | none => exact r
    | some Q => exact r.imp_right (.imp_left fun h => absurd h.1 (r7 Q rfl))
  · cases b with
    | none => exact r
    | some Q => exact ⟨fun h => absurd h (r7 Q rfl), r.2⟩
/-- Both values can go into both fields at once, and somebody has to stay undecided. -/
theorem direct_diag (hd : 0 < d) (hn : 0 < n) (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (av : ∀ v, Av (some v) (some v)) : Turn stamped t x τ x' τ' (fun _ => True) Av l none b y z i none := by
  by_cases op : ∀ Q, b = some Q → Q.stops = false
  · exact snare_out (w := true) hd nofun (av _) (av _) op
  · obtain ⟨Q, rfl, sQ⟩ : ∃ Q, b = some Q ∧ Q.stops = true := by simpa using op
    obtain ⟨y', k, fill, mix, -⟩ := keep_filled (stamped := stamped) hd hn old old' y
    exact ⟨0, trivial, y', y', fun j => by obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (fill j); rw [hv]; exact av v, .inl ⟨k, .inr (.inr ⟨stops_first sQ, .inr (.inl ⟨rfl, sQ, mix⟩)⟩)⟩⟩
/-- `y` has `w` and blanks, `(w, w)` and `(blank, !w)` are available, and somebody has to stay undecided. -/
theorem direct_two (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (av : Av (some w) (some w)) (av' : Av none (some (!w)))
    (one : ∀ q, y q ≠ some (!w)) {p q : Fin n} (hp : y p = some w) (hq : y q = none) : Turn stamped t x τ x' τ' (fun _ => True) Av l none b y z i none := by
  by_cases op : ∀ Q, b = some Q → Q.stops = false
  · exact snare_out hd nofun av av' op
  · obtain ⟨Q, rfl, sQ⟩ : ∃ Q, b = some Q ∧ Q.stops = true := by simpa using op
    obtain ⟨m, k, ⟨j, hj⟩, j', hj'⟩ := keep_two hd hn rep old old' one hp hq
    refine ⟨0, trivial, _, fun j => if y (m j) = some w then some w else some (!w), fun j => ?_, .inl ⟨k, .inr (.inr ⟨stops_first sQ, .inr (.inl ⟨rfl, sQ, (Bool.forall_bool' w).2 ⟨⟨j, if_pos hj⟩, j', if_neg (by rw [hj']; nofun)⟩⟩)⟩)⟩⟩
    rcases value_or_blank (one (m j)) with e | e <;> simp [e, av, av']
/-- **Where copying works and the fork writes the inputs itself.** -/
theorem direct_copies (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (m0 : M l₀) (av : ∀ q, Av (y q) (z q)) (lo : Loose Av)
    (r7 : ∀ Q, b = some Q → Q.first ≠ .cast) (F : Facts l none b y z i u) : Turn stamped t x τ x' τ' M Av l none b y z i u := by
  cases u with
  | some v =>
    obtain ⟨q, hq⟩ := F.value v rfl
    obtain ⟨m, k, share, ⟨j, hj⟩, -⟩ := keep_sample hd hn rep old old' y (fun q => helps b v (z q)) q (by rcases helps_cases b v with e | e <;> simp [e, hq])
    refine ⟨l₀, m0, _, _, fun j => av (m j), .inl ⟨k, ?_⟩⟩
    cases b with
    | none => exact ⟨j, (congrArg z hj).trans hq, nofun⟩
    | some Q => exact .inr (.inr ⟨r7 Q rfl, .inr (.inr (.inr ⟨v, rfl, ⟨j, (congrArg z hj).trans hq⟩, share⟩))⟩)
  | none =>
  by_cases cr : ∃ v, Av (some (!v)) (some v)
  · obtain ⟨v, h⟩ := cr; exact turn_cross m0 h
  have part := lo.part (not_exists.1 cr)
  rcases mixed_or_single z with mz | sz
  · by_cases di : ∀ v, Av (some v) (some v)
    · exact (direct_diag hd hn old old' di).any_leader r7 m0
    rcases part with pt | pt
    · exact absurd (fun v => by obtain ⟨q, hq⟩ := mz v; have := av q; rw [hq] at this; rwa [pt _ _ this] at this) di
    have vv : ∀ {q v}, y q = some v → Av (some v) (some v) := fun {q v} h => by have := av q; rw [h] at this; rwa [pt _ _ this] at this
    have yz : ∀ {q v}, y q = some v → z q = some v := fun {q v} h => pt _ _ (h ▸ av q)
    by_cases sil : ∀ q, y q = none
    · have nz : ∀ q, Av none (z q) := fun q => by have := av q; rwa [sil q] at this
      by_cases e : ∃ q, z q = none
      · obtain ⟨q, hq⟩ := e; exact turn_idle hn rep m0 (hq ▸ nz q) (F.none_in sil) (fun _ => sil) nofun
      · cases b with
        | none => exact absurd (F.direct rfl) e
        | some Q =>
          obtain ⟨z', rich, -⟩ := rich_at hd hn z 0 true
          refine ⟨l₀, m0, fun _ => none, z', fun j => ?_, .inl ⟨?_, .inr (.inr ⟨r7 Q rfl, .inl (rich.exact hn fun q h => e ⟨q, h⟩)⟩)⟩⟩
          · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (rich.1 j); obtain ⟨q, hq⟩ := mz v; rw [hv, ← hq]; exact nz q
          · rw [LGood, funext sil]; exact keeps_blank rep
    · obtain ⟨p, hp⟩ := Classical.not_forall.1 sil
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hp
      have one : ∀ q, y q ≠ some (!w) := fun q h => di ((Bool.forall_bool' w).2 ⟨vv hw, vv h⟩)
      obtain ⟨q, hq⟩ := mz (!w)
      have yq : y q = none := (value_or_blank (one q)).resolve_left fun e => by rw [yz e] at hq; cases w <;> cases hq
      exact (direct_two hd hn rep old old' (vv hw) (by have := av q; rwa [yq, hq] at this) one hw yq).any_leader r7 m0
  · -- `z` has at most one value. Copy, and let the blanks of `z` have their share.
    have nest : (∀ q, y q = none → z q = none) ∨ ∀ q, z q = none → y q = none :=
      part.imp (fun pt => blank_part fun {q v} h => pt _ _ (h ▸ av q)) fun pt => blank_part fun {q v} h => pt _ _ (h ▸ av q)
    by_cases e : ∃ q, z q = none
    · obtain ⟨q, hq⟩ := e
      obtain ⟨m, k, share, -, zero⟩ := keep_sample hd hn rep old old' y (fun q => z q == none) q (by simp [hq])
      have z0 : z (m 0) = none := by
        refine beq_iff_eq.1 (zero ?_)
        rcases nest with h | h
        · exact (Classical.exists_or_forall_not fun r => y r = none).imp_left fun ⟨r, hr⟩ => ⟨r, by simp [h r hr], hr⟩
        · exact .inl ⟨q, by simp [hq], h q hq⟩
      refine ⟨l₀, m0, _, _, fun j => av (m j), .inl ⟨k, ?_⟩⟩
      cases b with
      | none => exact ⟨0, z0, fun _ => rfl⟩
      | some Q => exact .inr (.inr ⟨r7 Q rfl, .inr (.inr (.inl ⟨rfl, sz, share⟩))⟩)
    · cases b with
      | none => exact absurd (F.direct rfl) e
      | some Q =>
        obtain ⟨m, k, -⟩ := keep_sample hd hn rep old old' y (fun _ => true) ⟨0, hn⟩ rfl
        exact ⟨l₀, m0, _, _, fun j => av (m j), .inl ⟨k, .inr (.inr ⟨r7 Q rfl, .inr (.inr (.inl ⟨rfl, sz, by rw [num_zero.2 fun q h => e ⟨q, h⟩, slot_zero hn]; exact Nat.zero_le _⟩))⟩)⟩⟩

/-- **From both values without blanks, guards `any` and `all`.** Every small machine can take any value in `y'` and nothing in `z'`, or the value that `z` has in both. Here somebody decides. -/
theorem turn_any_all (hd : 0 < d) (hn : 0 < n) (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (av : ∀ v, Av (some v) none) (av' : ∀ q v, z q = some v → Av (some v) (some v)) (yz : ∀ q v, z q = some v → y q = some v)
    (r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast) (F : Facts l a b y z i (some v)) : Turn stamped t x τ x' τ' (fun _ => True) Av l a b y z i (some v) := by
  obtain ⟨q, hq⟩ := F.value v rfl
  cases a with
  | some P =>
    by_cases bc : P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast
    · obtain ⟨c, Q, rfl, c'⟩ := bc
      have := F.lead_out Q rfl c' v rfl
      exact turn_cast (l₀ := 0) trivial (by rw [this, yz l v this]; exact av' l v this) c c'
    have apart : ∀ q, z q = some v → y q ≠ some (!v) := fun q h e => by rw [yz q v h] at e; cases v <;> cases e
    by_cases o : ∃ q, z q = some (!v)
    · obtain ⟨r, hr⟩ := o
      exact turn_diag hd hn bc ((Bool.forall_bool' v).2 ⟨av' q v hq, av' r _ hr⟩) fun v' e => by cases e; exact ⟨⟨q, hq⟩, apart⟩
    · exact turn_fill hd hn bc (av' q v hq) (av _) (not_exists.1 o) ⟨q, hq⟩ apart (fun Q h e => F.lead_out Q h e v rfl) (F.lead_in P rfl)
  | none =>
    obtain ⟨y', k, fill, mix, share⟩ := keep_filled (stamped := stamped) hd hn old old' y
    -- `z'` has the value of `y'` if that occurs in `z`, and is blank elsewhere.
    have : ∀ j, ∃ u, Av (y' j) u ∧ ((∃ q, z q = y' j) → u = y' j) := fun j => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (fill j)
      by_cases e : ∃ q, z q = y' j
      · obtain ⟨q, hq⟩ := e; exact ⟨y' j, by rw [hv]; exact av' q v (hq.trans hv), fun _ => rfl⟩
      · exact ⟨none, by rw [hv]; exact av v, fun h => absurd h e⟩
    obtain ⟨z', hz'⟩ := Classical.skolem.1 this
    refine ⟨0, trivial, y', z', fun j => (hz' j).1, .inl ⟨k, .of_share hd hn ⟨q, hq⟩ ?_ (fun ⟨r, hr⟩ j => ?_) fun Q h e => absurd e (r7 (.inl rfl) Q (.inr h))⟩⟩
    · exact share_mono (share v) (fun r hr => by simpa using yz r v (by simpa using hr)) fun j hj => by
        have : y' j = some v := by simpa using hj
        simpa [this] using (hz' j).2 ⟨q, hq.trans this.symm⟩
    · rw [(hz' j).2 ((vote_cases (fill j) v).elim (fun e => ⟨q, hq.trans e.symm⟩) fun e => ⟨r, hr.trans e.symm⟩)]; exact fill j

/-- **From both values without blanks, guards `all` and `any`.** Every small machine can take nothing in `y'` and any value in `z'`, or the value that `y` has in both. Here some input is written. -/
theorem turn_all_any (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (av : ∀ v, Av none (some v)) (av' : ∀ q v, y q = some v → Av (some v) (some v)) (yz : ∀ q v, y q = some v → z q = some v)
    (r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast) (wr : ∃ q, y q ≠ none) (w : u = none → ∃ p, i p ≠ none) (F : Facts l a b y z i u) :
    Turn stamped t x τ x' τ' (fun _ => True) Av l a b y z i u := by
  -- Everybody has `w` in `y`, and then also in `z`.
  have const : ∀ w, (∀ q, y q = some w) → Turn stamped t x τ x' τ' (fun _ => True) Av l a b y z i u := fun w h =>
    turn_const (l₀ := 0) hd hn rep old old' trivial (av' ⟨0, hn⟩ w (h _)) h (fun q => yz q w (h q)) fun e => by obtain ⟨q, hq⟩ := F.direct e; rw [← hq]; exact yz q w (h q)
  obtain ⟨p, hp⟩ := wr
  obtain ⟨w', hp⟩ := Option.ne_none_iff_exists'.1 hp
  cases a with
  | some P =>
    by_cases bc : P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast
    · obtain ⟨c, Q, rfl, c'⟩ := bc
      refine turn_cast (l₀ := 0) trivial ?_ c c'
      rcases hy : y l with _ | v
      · cases u with
        | none => exact absurd hy (F.lead_in P rfl c (w rfl))
        | some v => rw [F.lead_out Q rfl c' v rfl]; exact av v
      · rw [yz l v hy]; exact av' l v hy
    rcases mixed_or_single y with my | ⟨v, one⟩
    · refine turn_diag hd hn bc (fun v => by obtain ⟨q, hq⟩ := my v; exact av' q v hq) fun v e => ⟨F.value v e, fun q h h' => ?_⟩
      rw [yz q _ h'] at h; cases v <;> cases h
    · obtain rfl : v = !w' := Bool.eq_not.2 fun e => one p (e ▸ hp)
      by_cases e : ∃ q, y q = none
      · obtain ⟨q, hq⟩ := e
        exact turn_two hd hn bc (av' p w' hp) (av _) one hp hq (fun q => yz q w') F.value F.lead_out fun _ => .inl (av _)
      · exact const w' fun q => (value_or_blank (one q)).resolve_right fun h => e ⟨q, h⟩
  | none =>
    have r7 : ∀ Q, b = some Q → Q.first ≠ .cast := fun Q h => r7 (.inl rfl) Q (.inr h)
    cases u with
    | none =>
      rcases mixed_or_single y with my | ⟨v, one⟩
      · exact direct_diag hd hn old old' fun v => by obtain ⟨q, hq⟩ := my v; exact av' q v hq
      · obtain rfl : v = !w' := Bool.eq_not.2 fun e => one p (e ▸ hp)
        by_cases e : ∃ q, y q = none
        · obtain ⟨q, hq⟩ := e; exact direct_two hd hn rep old old' (av' p w' hp) (av _) one hp hq
        · exact const w' fun q => (value_or_blank (one q)).resolve_right fun h => e ⟨q, h⟩
    | some v =>
      -- Copy `y`, and take `v` in `z'` unless that machine took `!v`.
      obtain ⟨q, hq⟩ := F.value v rfl
      have other : ∀ {r}, z r = some v → y r ≠ some (!v) := fun {r} h h' => by rw [yz r _ h'] at h; cases v <;> cases h
      obtain ⟨m, k, share, -⟩ := keep_sample hd hn rep old old' y (fun r => y r != some (!v)) q (bne_iff_ne.2 (other hq))
      refine ⟨0, trivial, _, fun j => if y (m j) = some (!v) then some (!v) else some v, fun j => ?_, .inl ⟨k, .of_share hd hn ⟨q, hq⟩ ?_ (fun _ j => ?_) fun Q h e => absurd e (r7 Q h)⟩⟩
      · rcases e : y (m j) with _ | v'
        · simpa [e] using av v
        · by_cases h : v' = !v
          · subst h; simpa [e] using av' _ _ e
          · obtain rfl : v' = v := by cases v <;> cases v' <;> simp_all
            simpa [e] using av' _ _ e
      · exact share_mono share (fun r hr => bne_iff_ne.2 (other (beq_iff_eq.1 hr))) fun j hj => by simp at hj; simp [hj]
      · by_cases e : y (m j) = some (!v) <;> simp [e]
end Machines
