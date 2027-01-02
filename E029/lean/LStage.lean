import LDeal
/-! One whole phase as two lines, and what the small system can do along one of them. -/
namespace Machines
variable {n d : Nat} {stamped f after : Bool} {t : Nat} {x : Fin n → Bool} {τ : Fin n → Nat} {x' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat} {l : Fin n} {l' l₀ : Fin (d + 1)}
  {i c : Fin n → Vote} {u : Vote} {w : Bool} {X : Sent n}

/-! ### The two lines of a phase -/

/-- The line from the inputs to the new inputs (`true`) or to the decisions (`false`), if there is one. -/
def Stage.side (b : Bool) : Stage → Option Line
  | stem k G rest => (rest.side b).map (.more k G)
  | fork k G H a c => some (match (if b then a else c) with | none => .last k (if b then G else H) | some P => .more k (if b then G else H) P)
  | apart a c => if b then a else c
/-- What a line makes of `X`, or nothing if there is no line. -/
def ends (d n : Nat) (l : Fin n) (a : Option Line) (X : Sent n) (o : Fin n → Vote) : Prop := match a with | none => o = fun _ => none | some P => P.run d n l X o

/-- Every run of a phase consists of a run of each line. -/
theorem Stage.sides (A : Stage) (r : A.run d n l X i c) : ends d n l (A.side true) X i ∧ ends d n l (A.side false) X c := by
  induction A generalizing X with
  | stem k G rest ih =>
    obtain ⟨y, r, r'⟩ := r
    have := ih r'
    constructor
    · have h := this.1; revert h; simp only [side]; cases rest.side true with
      | none => exact id
      | some P => exact fun h => ⟨y, r, h⟩
    · have h := this.2; revert h; simp only [side]; cases rest.side false with
      | none => exact id
      | some P => exact fun h => ⟨y, r, h⟩
  | fork k G H a b =>
    obtain ⟨y, z, r, ra, rb⟩ := r
    constructor
    · cases a with
      | none => cases ra; exact r.fst
      | some P => exact ⟨y, r.fst, ra⟩
    · cases b with
      | none => cases rb; exact r.swap.fst
      | some P => exact ⟨z, r.swap.fst, rb⟩
  | apart a b =>
    constructor
    · cases a <;> exact r.1
    · cases b <;> exact r.2
theorem ends_total {a : Option Line} (fa : ∀ P, a = some P → P.fits d stamped f) (hn : 0 < n) (X : Sent n) : ∃ o, ends d n l a X o := by
  cases a with
  | none => exact ⟨_, rfl⟩
  | some P => exact P.total (fa P rfl) hn X
theorem ltail_total {a : Option Line} (fa : ∀ P, a = some P → P.fits d stamped f) (hn : 0 < n) (y : Fin n → Vote) : ∃ o, ltail d n l a y o := by
  cases a with
  | none => exact ⟨_, rfl⟩
  | some P => exact P.total (fa P rfl) hn _
/-- Every run of the line to the inputs belongs to a run of the phase. -/
theorem Stage.extend_in (A : Stage) (fA : A.fits d stamped f) (hn : 0 < n) (r : ends d n l (A.side true) X i) : ∃ c, A.run d n l X i c := by
  induction A generalizing X f with
  | stem k G rest ih =>
    revert r; simp only [side]; cases e : rest.side true with
    | none =>
      intro r; obtain ⟨y, ry⟩ := Link.round_total (l := l) fA.1 hn X
      obtain ⟨c, h⟩ := ih (X := heard y) fA.2 (by rw [e]; exact r); exact ⟨c, y, ry, h⟩
    | some P => rintro ⟨y, ry, r⟩; obtain ⟨c, h⟩ := ih (X := heard y) fA.2 (by rw [e]; exact r); exact ⟨c, y, ry, h⟩
  | fork k G H a b =>
    obtain ⟨y, ry, ra⟩ : ∃ y, k.round d n l G X y ∧ ltail d n l a y i := by
      cases a with
      | none => exact ⟨i, r, rfl⟩
      | some P => exact r
    obtain ⟨z, rz⟩ := ry.other H
    obtain ⟨c, rc⟩ := ltail_total (l := l) fA.2.2.2.1 hn z
    exact ⟨c, y, z, rz, ra, rc⟩
  | apart a b => obtain ⟨c, rc⟩ := ends_total (l := l) fA.2 hn X; exact ⟨c, r, rc⟩
/-- Every run of the line to the decisions belongs to a run of the phase. -/
theorem Stage.extend_out (A : Stage) (fA : A.fits d stamped f) (hn : 0 < n) (r : ends d n l (A.side false) X c) : ∃ i, A.run d n l X i c := by
  induction A generalizing X f with
  | stem k G rest ih =>
    revert r; simp only [side]; cases e : rest.side false with
    | none =>
      intro r; obtain ⟨y, ry⟩ := Link.round_total (l := l) fA.1 hn X
      obtain ⟨i, h⟩ := ih (X := heard y) fA.2 (by rw [e]; exact r); exact ⟨i, y, ry, h⟩
    | some P => rintro ⟨y, ry, r⟩; obtain ⟨i, h⟩ := ih (X := heard y) fA.2 (by rw [e]; exact r); exact ⟨i, y, ry, h⟩
  | fork k G H a b =>
    obtain ⟨z, rz, rb⟩ : ∃ z, k.round d n l H X z ∧ ltail d n l b z c := by
      cases b with
      | none => exact ⟨c, r, rfl⟩
      | some P => exact r
    obtain ⟨y, ry⟩ := rz.other G
    obtain ⟨i, ri⟩ := ltail_total (l := l) fA.2.2.1 hn y
    exact ⟨i, y, z, ry.swap, ri, rb⟩
  | apart a b => obtain ⟨i, ri⟩ := ends_total (l := l) fA.1 hn X; exact ⟨i, ri, r⟩

/-- The lines follow the rules. -/
theorem Stage.fits_side (b : Bool) (A : Stage) (fA : A.fits d stamped f) {P : Line} (e : A.side b = some P) : P.fits d stamped f := by
  induction A generalizing f P with
  | stem k G rest ih =>
    simp only [side, Option.map_eq_some_iff] at e; obtain ⟨Q, e, rfl⟩ := e; exact ⟨fA.1, ih fA.2 e⟩
  | fork k G H a c =>
    obtain ⟨fG, fH, fa, fc, nc⟩ := fA
    cases b with
    | true => cases a with
      | none => simp [side] at e; subst e; exact ⟨fG, (nc (.inl rfl)).1⟩
      | some Q => simp [side] at e; subst e; exact ⟨fG, fa Q rfl⟩
    | false => cases c with
      | none => simp [side] at e; subst e; exact ⟨fH, (nc (.inr rfl)).1⟩
      | some Q => simp [side] at e; subst e; exact ⟨fH, fc Q rfl⟩
  | apart a c => cases b with
    | true => exact fA.1 P e
    | false => exact fA.2 P e
/-- If no positive share follows a `conv` round in the phase, this is true of each line. -/
theorem Stage.light_side (b : Bool) (A : Stage) (h : A.light after) {P : Line} (e : A.side b = some P) : P.light after := by
  induction A generalizing after P with
  | stem k G rest ih =>
    simp only [side, Option.map_eq_some_iff] at e; obtain ⟨Q, e, rfl⟩ := e; exact ⟨h.1, ih h.2 e⟩
  | fork k G H a c =>
    obtain ⟨z, ha, hc⟩ := h
    cases b with
    | true => cases a with
      | none => simp [side] at e; subst e; exact fun h => (z h).1
      | some Q => simp [side] at e; subst e; exact ⟨fun h => (z h).1, ha Q rfl⟩
    | false => cases c with
      | none => simp [side] at e; subst e; exact fun h => (z h).2
      | some Q => simp [side] at e; subst e; exact ⟨fun h => (z h).2, hc Q rfl⟩
  | apart a c => cases b with
    | true => exact h.1 P e
    | false => exact h.2 P e

/-! ### Live lines -/

/-- The phase has this line, and no positive share follows a `conv` round on it. Only such a line can deliver anything, if there are `d` machines or more. -/
def Stage.Live (b : Bool) (A : Stage) (after : Bool) : Prop := ∃ P, A.side b = some P ∧ P.light after
/-- A line that is not live delivers nothing. -/
theorem ends_dead {b : Bool} {A : Stage} (big : d ≤ n ∨ A.light false) (h : ¬ A.Live b false) {o : Fin n → Vote} (r : ends d n l (A.side b) X o) : o = fun _ => none := by
  cases e : A.side b with
  | none => rw [e] at r; exact r
  | some P =>
    rw [e] at r
    have nl : ¬ P.light false := fun l => h ⟨P, e, l⟩
    exact P.dead (big.resolve_right fun l => nl (A.light_side b l e)) nl nofun r

/-! ### Along one line -/

/-- **The first round.** From inputs that represent the large ones the small system can follow, if the small leader has the input of the large one. -/
theorem hold_first (hd : 0 < d) (hn : 0 < n) {k : Link} {G : Guard} {y : Fin n → Vote} {M : Fin (d + 1) → Prop} (fk : k.fits d stamped true G) (rep : Rep d stamped x τ x' τ') (hl : x' l₀ = x l) (m0 : M l₀)
    (r : k.round d n l G (inputs stamped x τ) y) : Holds True M (k.way == .conv) l l₀ y fun l' y' => k.round d (d + 1) l' G (inputs stamped x' τ') y' := by
  have exact_ : stamped = false → Exact (full x) (full x') := fun e => by subst e; exact ⟨.inl fun _ => nofun, by simpa [Rep] using rep⟩
  have r2 := Link.round_iff.1 r
  cases w : k.way with
  | all =>
    refine .of_votes m0 fun l' _ y' hy => ?_
    cases stamped with
    | false => exact all_votes (s := full x) (s' := full x') hd hn fk w (exact_ rfl) r hy
    | true =>
      obtain ⟨T, hT⟩ := latest_copy hd hn rep
      obtain ⟨S, ok, hS⟩ := (Link.round2_all fk w).1 r2
      obtain ⟨m, hm⟩ := Classical.skolem.1 hy
      have g := fun j => (hT (S (m j))).2 G fk.1.1 (fk.2.2.2 rfl rfl) (y' j) (hm j ▸ (hS _).1)
      exact Link.round_iff.2 ((Link.round2_all fk w).2 ⟨fun j => T (S (m j)), ⟨fun c hc j => (hT _).1 c (fk.1.2.2.2 c hc).1 (ok.1 c hc _), fun e i j => congrArg T (ok.2 e (m i) (m j))⟩, fun j => ⟨g j, g j⟩⟩)
  | cast =>
    obtain ⟨-, o, cp⟩ := cast_votes hd fk fk w (says_inputs stamped x τ l) (hl ▸ says_inputs stamped x' τ' l₀) r2
    exact .inr (.inl ⟨single_of o, fun y' h => Link.round_iff.2 (cp y' h)⟩)
  | conv =>
    obtain ⟨S, ok, ⟨hS, -⟩, -⟩ := (Link.round2_conv fk w).1 r2
    obtain ⟨S', ok', h'⟩ : ∃ S', (∀ c, k.net.hear = some c → c * (d + 1) < d * count S') ∧ G.gives d (d + 1) (inputs stamped x' τ' S') (y l) := by
      cases stamped with
      | false => exact (copy_one hd hn fk.1 fk.1 (.inl ⟨Nat.le_refl _, .inr (.inl rfl)⟩) (exact_ rfl) ok ⟨hS, hS⟩).imp fun _ h => ⟨h.1, h.2.1⟩
      | true =>
        obtain ⟨T, hT⟩ := latest_copy hd hn rep
        exact ⟨T S, fun c hc => (hT S).1 c (fk.1.2.2.2 c hc).1 (ok c hc), (hT S).2 G fk.1.1 (fk.2.2.2 rfl rfl) _ hS⟩
    exact .inr (.inr ⟨rfl, y l, (conv_only fk w r2).1, Link.round_iff.2 (conv_copy fk w ok' ⟨h', h'⟩)⟩)
/-- From the inputs the small system can follow along every line. -/
theorem Line.follows_inputs (hd : 0 < d) (hn : 0 < n) (P : Line) (fP : P.fits d stamped true) (light : P.light false) (rep : Rep d stamped x τ x' τ') (hl : x' l₀ = x l) {g : Fin n → Vote}
    (r : P.run d n l (inputs stamped x τ) g) : Holds True (· = l₀) false l l₀ g fun l' g' => P.run d (d + 1) l' (inputs stamped x' τ') g' := by
  cases P with
  | last k G => have := hold_first (M := (· = l₀)) hd hn fP.1 rep hl rfl r; rwa [beq_eq_false_iff_ne.2 fP.2] at this
  | more k G rest =>
    obtain ⟨z, r, t⟩ := r
    have := hold_first (M := (· = l₀)) hd hn fP.1 rep hl rfl r
    exact (rest.follows (M := (· = l₀)) hd hn fP.2 light.2 rfl this t (.inl trivial)).mono rfl fun _ _ _ ⟨z', r', t'⟩ => ⟨z', r', t'⟩

/-- If one of the lines is not live, or only one line counts, the small system can follow along the other. -/
theorem follows_one (hd : 0 < d) (hn : 0 < n) {A : Stage} (fA : A.fits d stamped true) (big : d ≤ n ∨ A.light false) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t)
    (r : A.run d n l (inputs stamped x τ) i c) {p : Fin n} (hp : c p = u) (h : ¬ A.Live true false ∨ ¬ A.Live false false) :
    Follows stamped t x τ x' τ' (fun l' => A.run d (d + 1) l' (inputs stamped x' τ')) i u := by
  have ⟨ri, rc⟩ := A.sides r
  obtain ⟨l', hl⟩ := rep.leader hd hn l
  rcases h with h | h
  · obtain rfl := ends_dead big h ri
    have quiet : ∀ {l' i' c'}, A.run d (d + 1) l' (inputs stamped x' τ') i' c' → i' = fun _ => none := fun r => ends_dead (.inl (Nat.le_succ d)) h (A.sides r).1
    by_cases h' : A.Live false false
    · obtain ⟨Q, e, lQ⟩ := h'
      rw [e] at rc
      have := Holds.hit (M := (· = l')) (Q.follows_inputs hd hn (A.fits_side false fA e) lQ rep hl rc) rfl hp
      obtain ⟨i', r'⟩ := A.extend_out (l := l') fA (Nat.succ_pos d) (by rw [e]; exact this)
      exact ⟨l', i', _, r', .inl ⟨by rw [quiet r']; exact keeps_blank rep, 0, rfl, fun _ => rfl⟩⟩
    · obtain rfl := ends_dead big h' rc
      obtain ⟨i', r'⟩ := ends_total (l := l') (a := A.side true) (fun P => A.fits_side true fA) (Nat.succ_pos d) (inputs stamped x' τ')
      obtain ⟨c', r'⟩ := A.extend_in fA (Nat.succ_pos d) r'
      exact ⟨l', i', c', r', .inl ⟨by rw [quiet r']; exact keeps_blank rep, 0, by rw [ends_dead (.inl (Nat.le_succ d)) h' (A.sides r').2]; exact hp, fun _ => rfl⟩⟩
  · obtain rfl := ends_dead big h rc
    by_cases h' : A.Live true false
    · obtain ⟨P, e, lP⟩ := h'
      rw [e] at ri
      obtain ⟨i', r', k⟩ := Holds.keep (M := (· = l')) hd hn rep old old' rfl (P.follows_inputs hd hn (A.fits_side true fA e) lP rep hl ri)
      obtain ⟨c', r'⟩ := A.extend_in (l := l') fA (Nat.succ_pos d) (by rw [e]; exact r')
      exact ⟨l', i', c', r', .inl ⟨k, 0, by rw [ends_dead (.inl (Nat.le_succ d)) h (A.sides r').2]; exact hp, fun _ => rfl⟩⟩
    · obtain rfl := ends_dead big h' ri
      obtain ⟨i', r'⟩ := ends_total (l := l') (a := A.side true) (fun P => A.fits_side true fA) (Nat.succ_pos d) (inputs stamped x' τ')
      obtain ⟨c', r'⟩ := A.extend_in fA (Nat.succ_pos d) r'
      exact ⟨l', i', c', r', .inl ⟨by rw [ends_dead (.inl (Nat.le_succ d)) h' (A.sides r').1]; exact keeps_blank rep, 0,
        by rw [ends_dead (.inl (Nat.le_succ d)) h (A.sides r').2]; exact hp, fun _ => rfl⟩⟩

/-! ### What the runs need, apart from the joint theorem -/

/-- Two different decisions in one phase. -/
theorem stage_both (hd : 0 < d) (hn : 0 < n) {A : Stage} (fA : A.fits d stamped true) (big : d ≤ n ∨ A.light false) (rep : Rep d stamped x τ x' τ')
    (r : A.run d n l (inputs stamped x τ) i c) (m : Mixed c) : ∃ l' i' c', A.run d (d + 1) l' (inputs stamped x' τ') i' c' ∧ Mixed c' := by
  obtain ⟨l', hl⟩ := rep.leader hd hn l
  have rc := (A.sides r).2
  have h' : A.Live false false := Classical.byContradiction fun h => by obtain rfl := ends_dead big h rc; obtain ⟨q, hq⟩ := m true; cases hq
  obtain ⟨Q, e, lQ⟩ := h'
  rw [e] at rc
  rcases Q.follows_inputs hd hn (A.fits_side false fA e) lQ rep hl rc with h | ⟨⟨v, h⟩, -⟩ | ⟨e, -⟩
  · obtain ⟨c', rich, -⟩ := rich_at hd hn c 0 true
    obtain ⟨i', r'⟩ := A.extend_out (l := l') fA (Nat.succ_pos d) (by rw [e]; exact (h l' rfl).1 c' rich.1)
    exact ⟨l', i', c', r', rich.2.1⟩
  · obtain ⟨q, hq⟩ := m v; exact absurd hq (h q)
  · cases e
/-- What one large machine ends with, a decision or nothing, machine 0 can end with too, whatever happens to the inputs. -/
theorem stage_hits (hd : 0 < d) (hn : 0 < n) {A : Stage} (fA : A.fits d stamped true) (big : d ≤ n ∨ A.light false) (rep : Rep d stamped x τ x' τ')
    (r : A.run d n l (inputs stamped x τ) i c) {p : Fin n} (hp : c p = u) : ∃ l' i' c', A.run d (d + 1) l' (inputs stamped x' τ') i' c' ∧ c' 0 = u := by
  obtain ⟨l', hl⟩ := rep.leader hd hn l
  have rc := (A.sides r).2
  by_cases h' : A.Live false false
  · obtain ⟨Q, e, lQ⟩ := h'
    rw [e] at rc
    have := Holds.hit (M := (· = l')) (Q.follows_inputs hd hn (A.fits_side false fA e) lQ rep hl rc) rfl hp
    obtain ⟨i', r'⟩ := A.extend_out (l := l') fA (Nat.succ_pos d) (by rw [e]; exact this)
    exact ⟨l', i', _, r', rfl⟩
  · obtain ⟨c', r'⟩ := ends_total (l := l') (a := A.side false) (fun P => A.fits_side false fA) (Nat.succ_pos d) (inputs stamped x' τ')
    obtain ⟨i', r'⟩ := A.extend_out fA (Nat.succ_pos d) r'
    obtain rfl := ends_dead big h' rc
    exact ⟨l', i', c', r', by rw [ends_dead (.inl (Nat.le_succ d)) h' (A.sides r').2]; exact hp⟩
/-- From inputs that are mostly `w` a phase can leave them so. -/
theorem stage_calm (hd : 0 < d) {A : Stage} (fA : A.fits d stamped true) (old' : ∀ j, τ' j ≤ t) (h : Mostly d stamped x' τ' w) :
    ∃ l' i' c', A.run d (d + 1) l' (inputs stamped x' τ') i' c' ∧ Mostly d stamped (next x' i') (stamp t τ' i') w := by
  by_cases h' : A.Live true false
  · obtain ⟨P, e, lP⟩ := h'
    obtain ⟨l', r'⟩ := P.sends_inputs hd (A.fits_side true fA e) lP h
    obtain ⟨c', r'⟩ := A.extend_in (l := l') fA (Nat.succ_pos d) (by rw [e]; exact r')
    exact ⟨l', _, c', r', mostly_written hd old' (by rw [num_const]; omega)⟩
  · obtain ⟨i', r'⟩ := ends_total (l := 0) (a := A.side true) (fun P => A.fits_side true fA) (Nat.succ_pos d) (inputs stamped x' τ')
    obtain ⟨c', r'⟩ := A.extend_in fA (Nat.succ_pos d) r'
    refine ⟨0, i', c', r', ?_⟩
    rw [ends_dead (.inl (Nat.le_succ d)) h' (A.sides r').1, (next_blank x' τ' t).1, (next_blank x' τ' t).2]; exact h
/-- From inputs that are mostly `w`, everybody can decide `w` if the line to the decisions is live. -/
theorem stage_sends (hd : 0 < d) {A : Stage} (fA : A.fits d stamped true) (h : Mostly d stamped x' τ' w) (h' : A.Live false false) :
    ∃ l' i', A.run d (d + 1) l' (inputs stamped x' τ') i' fun _ => some w := by
  obtain ⟨Q, e, lQ⟩ := h'
  obtain ⟨l', r'⟩ := Q.sends_inputs hd (A.fits_side false fA e) lQ h
  obtain ⟨i', r'⟩ := A.extend_out (l := l') fA (Nat.succ_pos d) (by rw [e]; exact r')
  exact ⟨l', i', r'⟩
/-- A phase never gets stuck. -/
theorem stage_total {A : Stage} (fA : A.fits d stamped true) (hn : 0 < n) (X : Sent n) : ∃ i c, A.run d n l X i c := by
  obtain ⟨i, r⟩ := ends_total (l := l) (a := A.side true) (fun P => A.fits_side true fA) hn X
  exact ⟨i, A.extend_in fA hn r⟩
end Machines
