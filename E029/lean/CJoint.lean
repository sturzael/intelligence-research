import CDeal
/-! From the fork to the end of the phase, and the whole phase: LDone.lean, the joint part of LStage.lean and LJoint.lean once more, line by line, for any way `K` in which the small inputs can keep up.
The inputs `x`, `x'` that are sent in the first round have to represent each other (`rep`), but `K` need not have anything to do with them. This is what makes coins possible. -/
namespace Machines.Kept
variable {n d : Nat} {K : (Fin n → Vote) → (Fin (d + 1) → Vote) → Prop} {stamped f after : Bool} {x : Fin n → Bool} {τ : Fin n → Nat} {x' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat} {l : Fin n} {l' l₀ : Fin (d + 1)}
  {k : Link} {G H : Guard} {a b : Option Line} {s y z i c : Fin n → Vote} {y' z' : Fin (d + 1) → Vote} {u : Vote} {X : Sent n} {X' : Sent (d + 1)} {M : Fin (d + 1) → Prop}
  {out : Fin (d + 1) → (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop} {real : Fin (d + 1) → (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop}

/-- Both values are decided at once, or `u` is decided while `d` machines write `!u` as their new input. -/
def Trap (i' c' : Fin (d + 1) → Vote) : Prop := Mixed c' ∨ ∃ u, (∃ j, c' j = some u) ∧ d ≤ num i' (some (!u))
/-- As `Machines.Follows`. -/
def Follows (K : (Fin n → Vote) → (Fin (d + 1) → Vote) → Prop) (out : Fin (d + 1) → (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop) (i : Fin n → Vote) (u : Vote) : Prop :=
  ∃ l' i' c', out l' i' c' ∧ ((K i i' ∧ Hits c' u) ∨ Trap i' c')

theorem holds_keep {R : Fin (d + 1) → (Fin (d + 1) → Vote) → Prop} {B : Prop} (_ : 0 < d) (hn : 0 < n) (kp : Keeper n d K) (m0 : M l₀) (h : Holds B M false l l₀ i R) : ∃ i', R l₀ i' ∧ K i i' := by
  rcases h with h | ⟨-, h⟩ | ⟨e, -⟩
  · obtain ⟨i', k, f, -⟩ := kp.filled i; exact ⟨i', (h l₀ m0).1 i' f, k⟩
  · obtain ⟨m, k⟩ := kp.any hn i; exact ⟨_, h _ fun j => ⟨m j, rfl⟩, k⟩
  · cases e

/-- The input side keeps up from any good `y'`. -/
theorem LGood.done (hd : 0 < d) (hn : 0 < n) (fa : ∀ P, a = some P → P.fits d stamped false) (la : ∀ P, a = some P → P.light false)
    (kp : Keeper n d K) (r : ltail d n l a y i) (g : LGood K l l' a y i y') :
    ∃ i', ltail d (d + 1) l' a y' i' ∧ K i i' := by
  cases a with
  | none => cases r; exact ⟨y', rfl, g⟩
  | some P =>
    have fP := fa P rfl; have lP := la P rfl
    have quiet : (∀ p, i p = none) → P.run d (d + 1) l' (heard y') (fun _ => none) → ∃ i', ltail d (d + 1) l' (some P) y' i' ∧ K i i' :=
      fun e r => ⟨_, r, by rw [funext e]; exact kp.blank⟩
    have go : ∀ B : Prop, Holds B (· = l') false l l' i (fun l'' g' => l'' = l' ∧ P.run d (d + 1) l' (heard y') g') → ∃ i', ltail d (d + 1) l' (some P) y' i' ∧ K i i' := fun B h => by
      obtain ⟨i', ⟨-, r⟩, k⟩ := holds_keep (M := (· = l')) hd hn kp rfl h; exact ⟨i', r, k⟩
    rcases g with ⟨e, o⟩ | ⟨c, e⟩ | ⟨nc, ex | ⟨rich, w⟩⟩
    · exact quiet o (by rw [funext e]; exact P.blank fP (Nat.succ_pos d))
    · exact go True (P.begins hd hn fP lP r (.inl trivial) (.inl ⟨c, e⟩))
    · exact go True (P.begins hd hn fP lP r (.inl trivial) (.inr ⟨nc, .inl ex⟩))
    · by_cases w' : ∃ p, i p ≠ none
      · exact go False (P.begins hd hn fP lP r (.inr w') (.inr ⟨nc, .inr ⟨rich, id⟩⟩))
      · exact quiet (by simpa using w') (P.loses hd fP (w.resolve_left w') rich.2.1)

/-- From a snare the small system can trap itself. -/
theorem snare_done (hd : 0 < d) (fa : ∀ P, a = some P → P.fits d stamped false) (fb : ∀ P, b = some P → P.fits d stamped false) (la : ∀ P, a = some P → P.light false) (lb : ∀ P, b = some P → P.light false)
    (g : Snare l' a b y' z') : ∃ i' c', ltail d (d + 1) l' a y' i' ∧ ltail d (d + 1) l' b z' c' ∧ Trap i' c' := by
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
  exact ⟨i', c', r, q, .inr ⟨!w, h, by rw [Bool.not_not]; exact e⟩⟩

/-- **What a good turn at the fork gives for the whole phase.** -/
theorem Turn.follows {Av : Vote → Vote → Prop} (hd : 0 < d) (hn : 0 < n) (fa : ∀ P, a = some P → P.fits d stamped false) (fb : ∀ P, b = some P → P.fits d stamped false)
    (la : ∀ P, a = some P → P.light false) (lb : ∀ P, b = some P → P.light false) (kp : Keeper n d K)
    (ra : ltail d n l a y i) (rb : ltail d n l b z c) {p : Fin n} (hp : c p = u) (h : Turn K M Av l a b y z i u)
    {out : Fin (d + 1) → (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop}
    (back : ∀ l' y' z' i' c', M l' → (∀ j, Av (y' j) (z' j)) → ltail d (d + 1) l' a y' i' → ltail d (d + 1) l' b z' c' → out l' i' c') : Follows K out i u := by
  obtain ⟨l', m, y', z', av, ⟨g, h⟩ | g⟩ := h
  · obtain ⟨i', r, k⟩ := LGood.done hd hn fa la kp ra g
    obtain ⟨c', q, h⟩ := h.done hd hn fb lb rb hp
    exact ⟨l', i', c', back _ _ _ _ _ m av r q, .inl ⟨k, h⟩⟩
  · obtain ⟨i', c', r, q, h⟩ := snare_done hd fa fb la lb g
    exact ⟨l', i', c', back _ _ _ _ _ m av r q, .inr h⟩
/-- If one of the lines is not live, or only one line counts, the small system can follow along the other. -/
theorem follows_one (hd : 0 < d) (hn : 0 < n) {A : Stage} (fA : A.fits d stamped true) (big : d ≤ n ∨ A.light false) (rep : Rep d stamped x τ x' τ') (kp : Keeper n d K)
    (r : A.run d n l (inputs stamped x τ) i c) {p : Fin n} (hp : c p = u) (h : ¬ A.Live true false ∨ ¬ A.Live false false) :
    Follows K (fun l' => A.run d (d + 1) l' (inputs stamped x' τ')) i u := by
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
      exact ⟨l', i', _, r', .inl ⟨by rw [quiet r']; exact kp.blank, 0, rfl, fun _ => rfl⟩⟩
    · obtain rfl := ends_dead big h' rc
      obtain ⟨i', r'⟩ := ends_total (l := l') (a := A.side true) (fun P => A.fits_side true fA) (Nat.succ_pos d) (inputs stamped x' τ')
      obtain ⟨c', r'⟩ := A.extend_in fA (Nat.succ_pos d) r'
      exact ⟨l', i', c', r', .inl ⟨by rw [quiet r']; exact kp.blank, 0, by rw [ends_dead (.inl (Nat.le_succ d)) h' (A.sides r').2]; exact hp, fun _ => rfl⟩⟩
  · obtain rfl := ends_dead big h rc
    by_cases h' : A.Live true false
    · obtain ⟨P, e, lP⟩ := h'
      rw [e] at ri
      obtain ⟨i', r', k⟩ := holds_keep (M := (· = l')) hd hn kp rfl (P.follows_inputs hd hn (A.fits_side true fA e) lP rep hl ri)
      obtain ⟨c', r'⟩ := A.extend_in (l := l') fA (Nat.succ_pos d) (by rw [e]; exact r')
      exact ⟨l', i', c', r', .inl ⟨k, 0, by rw [ends_dead (.inl (Nat.le_succ d)) h (A.sides r').2]; exact hp, fun _ => rfl⟩⟩
    · obtain rfl := ends_dead big h' ri
      obtain ⟨i', r'⟩ := ends_total (l := l') (a := A.side true) (fun P => A.fits_side true fA) (Nat.succ_pos d) (inputs stamped x' τ')
      obtain ⟨c', r'⟩ := A.extend_in fA (Nat.succ_pos d) r'
      exact ⟨l', i', c', r', .inl ⟨by rw [ends_dead (.inl (Nat.le_succ d)) h' (A.sides r').1]; exact kp.blank, 0,
        by rw [ends_dead (.inl (Nat.le_succ d)) h (A.sides r').2]; exact hp, fun _ => rfl⟩⟩

/-- A good deal in the round of the fork is enough. -/
theorem Deal.follows (hd : 0 < d) (hn : 0 < n) (fa : ∀ P, a = some P → P.fits d stamped false) (fb : ∀ P, b = some P → P.fits d stamped false)
    (la : ∀ P, a = some P → P.light false) (lb : ∀ P, b = some P → P.light false) (kp : Keeper n d K)
    (ra : ltail d n l a y i) (rb : ltail d n l b z c) {p : Fin n} (hp : c p = u) (h : Deal K real l a b y z i u)
    (back : ∀ l' y' z' i' c', real l' y' z' → ltail d (d + 1) l' a y' i' → ltail d (d + 1) l' b z' c' → out l' i' c') : Follows K out i u := by
  obtain ⟨M, Av, re, h⟩ := h
  exact h.follows hd hn fa fb la lb kp ra rb hp fun l' y' z' i' c' m av => back l' y' z' i' c' (re l' y' z' m av)

/-- If both fields are the same and have at most one value, and all votes in them can be copied in any way, this is a good deal. -/
theorem deal_same (hd : 0 < d) (hn : 0 < n) (kp : Keeper n d K) (e : z = y) {v : Vote} (o : ∀ p, y p = v ∨ y p = none)
    (cp : ∀ y' : Fin (d + 1) → Vote, (∀ j, ∃ q, y q = y' j) → real l₀ y' y')
    (r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast) (F : Facts l a b y z i u) : Deal K real l a b y z i u := by
  subst e
  refine deal_single (l₀ := l₀) (Av := fun u w => w = u ∧ ∃ q, z q = u) hd hn kp (single_of o) (single_of o) (fun q => ⟨rfl, q, rfl⟩) (.inl ⟨fun u v h => ?_, fun u h => h.1⟩) (fun v h => ?_) (fun y' z' h => ?_) r7 F
  · obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
  · have := h.1; cases v <;> cases this
  · rw [funext fun j => (h j).1]; exact cp y' fun j => (h j).2

/-- A `cast` round at the fork. -/
theorem deal_cast (hd : 0 < d) (hn : 0 < n) (kp : Keeper n d K) (fG : k.fits d stamped f G) (fH : k.fits d stamped f H) (w : k.way = .cast)
    {v : Vote} (says : Says X l v) (says' : Says X' l₀ v) (r : k.round2 d n l G H X y z) (re : ∀ y' z', k.round2 d (d + 1) l₀ G H X' y' z' → real l₀ y' z')
    (r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast) (F : Facts l a b y z i u) : Deal K real l a b y z i u := by
  obtain ⟨e, o, cp⟩ := cast_votes hd fG fH w says says' r
  exact deal_same hd hn kp e o (fun y' h => re _ _ (cp y' h)) r7 F

/-- After a `conv` round at the fork each side follows on its own, if the small leader has the same pair of votes. -/
theorem conv_follows (hd : 0 < d) (hn : 0 < n) {P Q : Line} (fP : P.fits d stamped false) (fQ : Q.fits d stamped false) (lP : P.light true) (lQ : Q.light true)
    (kp : Keeper n d K) (ho : y = only l (y l) ∧ z = only l (z l)) (ra : P.run d n l (heard y) i) (rb : Q.run d n l (heard z) c) {p : Fin n} (hp : c p = u)
    (back : ∀ i' c', P.run d (d + 1) l₀ (heard (only l₀ (y l))) i' → Q.run d (d + 1) l₀ (heard (only l₀ (z l))) c' → out l₀ i' c') : Follows K out i u := by
  have start : ∀ {y : Fin n → Vote}, y = only l (y l) → Holds True (· = l₀) true l l₀ y fun l' y' => l' = l₀ ∧ y' = only l₀ (y l) := fun {y} h => .inr (.inr ⟨rfl, y l, h, rfl, rfl⟩)
  obtain ⟨i', ⟨_, ⟨-, rfl⟩, ri⟩, kp⟩ := holds_keep (M := (· = l₀)) hd hn kp rfl (P.follows (M := (· = l₀)) hd hn fP lP rfl (start ho.1) ra (.inl trivial))
  obtain ⟨_, ⟨-, rfl⟩, rc⟩ := Holds.hit (M := (· = l₀)) (Q.follows (M := (· = l₀)) hd hn fQ lQ rfl (start ho.2) rb (.inl trivial)) rfl hp
  exact ⟨l₀, i', _, back _ _ ri rc, .inl ⟨kp, 0, rfl, fun _ => rfl⟩⟩
/-- If the small leader can take `!v` for the inputs and `v` for the decisions, the small system can trap itself. -/
theorem conv_cross (hd : 0 < d) {P Q : Line} (fP : P.fits d stamped false) (fQ : Q.fits d stamped false) (lP : P.light true) (lQ : Q.light true) {v : Bool}
    (back : ∀ i' c', P.run d (d + 1) l₀ (heard (only l₀ (some (!v)))) i' → Q.run d (d + 1) l₀ (heard (only l₀ (some v))) c' → out l₀ i' c') : Follows K out i u :=
  ⟨l₀, _, _, back _ _ (P.sends_on hd fP lP _) (Q.sends_on hd fQ lQ _), .inr (.inr ⟨v, ⟨0, rfl⟩, (by rw [num_const]; omega)⟩)⟩

/-- What both lines being live says about the fork. -/
theorem fork_light (h : ∀ b', (Stage.fork k G H a b).Live b' after) : (after = true → G.need = 0 ∧ H.need = 0) ∧ (∀ P, a = some P → P.light (k.way == .conv)) ∧ ∀ P, b = some P → P.light (k.way == .conv) := by
  obtain ⟨P, e, lP⟩ := h true; obtain ⟨Q, e', lQ⟩ := h false
  have hP : (after = true → G.need = 0) ∧ ∀ P, a = some P → P.light (k.way == .conv) := by
    cases a <;> simp [Stage.side] at e <;> subst e
    · exact ⟨lP, nofun⟩
    · exact ⟨lP.1, fun _ h => by cases h; exact lP.2⟩
  have hQ : (after = true → H.need = 0) ∧ ∀ P, b = some P → P.light (k.way == .conv) := by
    cases b <;> simp [Stage.side] at e' <;> subst e'
    · exact ⟨lQ, nofun⟩
    · exact ⟨lQ.1, fun _ h => by cases h; exact lQ.2⟩
  exact ⟨fun h => ⟨hP.1 h, hQ.1 h⟩, hP.2, hQ.2⟩
theorem stem_light {rest : Stage} (h : ∀ b', (Stage.stem k G rest).Live b' after) : (after = true → G.need = 0) ∧ ∀ b', rest.Live b' (k.way == .conv) := by
  have : ∀ b', (after = true → G.need = 0) ∧ rest.Live b' (k.way == .conv) := fun b' => by
    obtain ⟨P, e, lP⟩ := h b'
    simp only [Stage.side, Option.map_eq_some_iff] at e; obtain ⟨Q, e, rfl⟩ := e
    exact ⟨lP.1, Q, e, lP.2⟩
  exact ⟨(this true).1, fun b' => (this b').2⟩

/-- **The fork, after any field that the small system can follow to.** -/
theorem fork_field (hd : 0 < d) (hn : 0 < n) (fA : (Stage.fork k G H a b).fits d stamped false) (le : G.le H ∨ H.le G) (live : ∀ b', (Stage.fork k G H a b).Live b' after)
    (kp : Keeper n d K) {R : Fin (d + 1) → (Fin (d + 1) → Vote) → Prop} (h : Holds True (fun _ => True) after l l₀ s R)
    (r : (Stage.fork k G H a b).run d n l (heard s) i c) {p : Fin n} (hp : c p = u) :
    Follows K (fun l' i' c' => ∃ s', R l' s' ∧ (Stage.fork k G H a b).run d (d + 1) l' (heard s') i' c') i u := by
  obtain ⟨y, z, r, ra, rb⟩ := r
  have ra : ltail d n l a y i := ra
  have rb : ltail d n l b z c := rb
  obtain ⟨fG, fH, fa, fb, nc⟩ := fA
  have ⟨z0, la, lb⟩ := fork_light live
  have F := facts hd fa fb ra rb hp
  have r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast := fun h => (nc h).2
  by_cases w : k.way = .conv
  · -- Only the leader writes, and both sides go on with a line.
    obtain ⟨P, rfl⟩ : ∃ P, a = some P := Option.ne_none_iff_exists'.1 fun e => (nc (.inl e)).1 w
    obtain ⟨Q, rfl⟩ : ∃ Q, b = some Q := Option.ne_none_iff_exists'.1 fun e => (nc (.inr e)).1 w
    have lP : P.light true := by simpa [w] using la P rfl
    have lQ : Q.light true := by simpa [w] using lb Q rfl
    have ho := conv_only fG w r
    obtain ⟨S, ok, hS, -⟩ := (Link.round2_conv fG w).1 r
    -- It is enough that the small leader can take the same pair.
    have pair : ∀ s', R l₀ s' → (∃ S', (∀ c, k.net.hear = some c → c * (d + 1) < d * count S') ∧ Pair d (d + 1) G H s' S' (y l) (z l)) → _ := fun s' hs ⟨S', ok', h'⟩ =>
      conv_follows (l₀ := l₀) (out := fun l' i' c' => ∃ s', R l' s' ∧ (Stage.fork k G H (some P) (some Q)).run d (d + 1) l' (heard s') i' c') hd hn (fa P rfl) (fb Q rfl) lP lQ kp ho ra rb hp
        fun i' c' r1 r2 => ⟨s', hs, _, _, conv_copy fG w ok' h', r1, r2⟩
    rcases h with h | ⟨s1, h⟩ | ⟨e, v, rfl, h⟩
    · by_cases fs : Filled s
      · obtain ⟨s', rich, -⟩ := rich_at hd hn s l₀ true
        exact pair s' ((h l₀ trivial).1 s' rich.1) (copy_one hd hn fG.1 fH.1 le (rich.exact hn fs) ok hS)
      have blank := (h l₀ trivial).2 trivial (by simpa [Filled] using fs)
      have none_one : ∀ v w : Vote, v = none → w = none → ∃ S', (∀ c, k.net.hear = some c → c * (d + 1) < d * count S') ∧ Pair d (d + 1) G H (fun _ => none) S' v w := fun v w e1 e2 => by
        subst e1 e2
        have : ∀ (K : Guard) v, ¬ K.allows d (d + 1) (heard (fun _ : Fin (d + 1) => none) fun _ => true) v := fun K v a => by
          have := a.pos; rw [heard, count_zero.2 (by simp)] at this; exact Nat.lt_irrefl 0 this
        exact ⟨fun _ => true, fun c hc => by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (fG.1.2.2.2 c hc).1 (Nat.succ_pos d), this G, this H⟩
      obtain ⟨s', rich, -⟩ := rich_at hd hn s l₀ true
      have hs := (h l₀ trivial).1 s' rich.1
      have all : ∀ c, k.net.hear = some c → c * (d + 1) < d * count fun _ : Fin (d + 1) => true := fun c hc => by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (fG.1.2.2.2 c hc).1 (Nat.succ_pos d)
      have every : ∀ v w : Vote, (v = none ↔ G.pred = .all) → (w = none ↔ H.pred = .all) → Pair d (d + 1) G H s' (fun _ => true) v w := fun v w h1 h2 =>
        ⟨gives_everybody fG.1 rich.1 rich.2.1 h1, gives_everybody fH.1 rich.1 rich.2.1 h2⟩
      -- If the leader wrote nothing for the inputs, nothing is written there.
      have silent : y l = none → u = none → Follows K (fun l' i' c' => ∃ s', R l' s' ∧ (Stage.fork k G H (some P) (some Q)).run d (d + 1) l' (heard s') i' c') i u := fun e e' => by
        subst e'
        obtain rfl : i = fun _ => none := funext (F.none_in fun q => by rw [ho.1, e, only_none])
        obtain ⟨S', ok', h'⟩ := none_one none none rfl rfl
        refine ⟨l₀, fun _ => none, fun _ => none, ⟨_, blank, _, _, conv_copy fG w ok' h', ?_, ?_⟩, .inl ⟨kp.blank, 0, rfl, fun _ => rfl⟩⟩
        · show P.run _ _ _ (heard (only l₀ none)) _; rw [only_none]; exact P.blank (fa P rfl) (Nat.succ_pos d)
        · show Q.run _ _ _ (heard (only l₀ none)) _; rw [only_none]; exact Q.blank (fb Q rfl) (Nat.succ_pos d)
      have zl : ∀ v, u = some v → z l = some v := fun v e => by
        obtain ⟨q, hq⟩ := F.value v e
        rw [ho.2] at hq; by_cases e : q = l
        · simpa [only, e] using hq
        · simp [only, e] at hq
      rcases fG.1.any_or_all with pG | pG <;> rcases fH.1.any_or_all with pH | pH
      · exact conv_cross (v := true) (l₀ := l₀) hd (fa P rfl) (fb Q rfl) lP lQ fun i' c' r1 r2 => ⟨s', hs, _, _, conv_copy fG w all (every _ _ (by simp [pG]) (by simp [pH])), r1, r2⟩
      · rcases hz : z l with _ | v
        · rcases hy : y l with _ | v
          · refine silent hy (Option.eq_none_iff_forall_ne_some.2 fun v e => ?_); rw [zl v e] at hz; cases hz
          · exact pair s' hs ⟨_, all, every _ _ (by simp [hy, pG]) (by simp [hz, pH])⟩
        · have := follows_all hn rich.2.2 pH (le.resolve_right (by simp [Guard.le, pG, pH])) hS.1 (hz ▸ hS.2)
          obtain ⟨S', ok', h'⟩ := rich_one hd hn fH.1 rich ok (by rw [hz]; nofun) hS.2
          exact pair s' hs ⟨S', ok', by rw [this.1, ← hz]; rw [hz] at h' ⊢; exact (le.resolve_right (by simp [Guard.le, pG, pH])).allows h', h'⟩
      · rcases hy : y l with _ | v
        · rcases hu : u with _ | v
          · rw [← hu]; exact silent hy hu
          · have := zl v hu; rw [← hu]; exact pair s' hs ⟨_, all, every _ _ (by simp [hy, pG]) (by simp [this, pH])⟩
        · have le := le.resolve_left (by simp [Guard.le, pG, pH])
          have := follows_all hn rich.2.2 pG le hS.2 (hy ▸ hS.1)
          obtain ⟨S', ok', h'⟩ := rich_one hd hn fG.1 rich ok (by rw [hy]; nofun) hS.1
          exact pair s' hs ⟨S', ok', h', by rw [this.1]; rw [hy] at h'; exact le.allows h'⟩
      · refine pair s' hs ?_
        obtain ⟨T, ok', h'⟩ := copy_all (w := ⟨k.net.hear, false⟩) hd hn (G := G) (H := H) fG.1 fH.1 pG pH rich (S := fun _ => S) ⟨fun c hc _ => ok c hc, nofun⟩
          (fun _ => ⟨0, hn⟩) (fun _ => y l) (fun _ => z l) fun _ => hS
        exact ⟨T 0, fun c hc => ok'.1 c hc 0, h' 0⟩
    · obtain ⟨m, ex, -⟩ := sample_at hd hn s1 l l₀
      exact pair _ (h _ fun j => ⟨m j, rfl⟩) (copy_one hd hn fG.1 fH.1 le ex ok hS)
    · exact pair _ h (only_one hd fG.1 fH.1 (z0 e).1 (z0 e).2 hS)
  -- In the other rounds all can write.
  have la : ∀ P, a = some P → P.light false := by rwa [beq_eq_false_iff_ne.2 w] at la
  have lb : ∀ P, b = some P → P.light false := by rwa [beq_eq_false_iff_ne.2 w] at lb
  have done : Deal K (fun l' y' z' => ∃ s', R l' s' ∧ k.round2 d (d + 1) l' G H (heard s') y' z') l a b y z i u → _ := fun h =>
    h.follows (out := fun l' i' c' => ∃ s', R l' s' ∧ (Stage.fork k G H a b).run d (d + 1) l' (heard s') i' c') hd hn fa fb la lb kp ra rb hp
      fun l' y' z' i' c' ⟨s', hs, r⟩ r1 r2 => ⟨s', hs, y', z', r, r1, r2⟩
  cases w' : k.way with
  | conv => exact absurd w' w
  | cast =>
    have go : ∀ s', s' l₀ = s l → R l₀ s' → _ := fun s' e hs => done (deal_cast (l₀ := l₀) hd hn kp fG fH w' (says_heard s l) (e ▸ says_heard s' l₀) r (fun y' z' r => ⟨s', hs, r⟩) r7 F)
    rcases h with h | ⟨s1, h⟩ | ⟨-, v, rfl, h⟩
    · rcases e : s l with _ | v
      · exact go (fun _ => none) e.symm ((h l₀ trivial).2 trivial ⟨l, e⟩)
      · obtain ⟨s', rich, e'⟩ := rich_at hd hn s l₀ v; exact go s' (e'.trans e.symm) ((h l₀ trivial).1 s' rich.1)
    · obtain ⟨m, -, e⟩ := sample_at hd hn s1 l l₀; exact go _ (congrArg s e) (h _ fun j => ⟨m j, rfl⟩)
    · exact go _ (by simp [only]) h
  | all =>
    obtain ⟨S, ok, hS⟩ := Link.round2_table fG w' r
    have plain : ∀ {l' s' y' z'}, R l' s' → Machines.round2 d (d + 1) k.net G H s' y' z' → ∃ s', R l' s' ∧ k.round2 d (d + 1) l' G H (heard s') y' z' := fun hs r => ⟨_, hs, (Link.round2_plain fG w').2 r⟩
    have re : ∀ {r₁ r₂ : Fin (d + 1) → (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop}, (∀ l' y' z', r₁ l' y' z' → r₂ l' y' z') → Deal K r₁ l a b y z i u → Deal K r₂ l a b y z i u :=
      fun h ⟨M, Av, h1, h2⟩ => ⟨M, Av, fun l' y' z' m av => h _ _ _ (h1 l' y' z' m av), h2⟩
    rcases h with h | ⟨s1, h⟩ | ⟨e, v, rfl, h⟩
    · by_cases fs : Filled s
      · obtain ⟨s', rich, -⟩ := rich_at hd hn s l₀ true
        exact done (re (fun l' _ _ => plain ((h l' trivial).1 s' rich.1)) (deal_exact hd hn kp fG.1 fH.1 le (rich.exact hn fs) ok hS r7 F))
      · refine done (deal_free hd hn kp fG.1 fH.1 le ok hS (fun l' s' y' z' hs => plain ?_) r7 F)
        rcases hs with hs | hs
        · exact (h l' trivial).1 s' hs
        · rw [funext hs]; exact (h l' trivial).2 trivial (by simpa [Filled] using fs)
    · obtain ⟨m, ex, -⟩ := sample_at hd hn s1 l l₀
      have hs := h _ fun j => ⟨m j, rfl⟩
      obtain ⟨v, hv⟩ := s1
      -- Only `!v` was sent, so nothing else is written.
      have only_v : ∀ {q : Fin n} {K : Guard} {w}, K.gives d n (heard s (S q)) (some w) → w = !v := fun {q K w} g => by
        obtain ⟨q, hq⟩ := num_pos.1 (Nat.lt_of_lt_of_le (Guard.allows.pos g) (heard_le ..)); exact Bool.eq_not.2 fun e => hv q (e ▸ hq)
      refine done (deal_single (l₀ := l₀) (Av := fun u w => ∃ q, G.gives d n (heard s (S q)) u ∧ H.gives d n (heard s (S q)) w) hd hn kp
        ⟨v, fun q e => ?_⟩ ⟨v, fun q e => ?_⟩ (fun q => ⟨q, hS q⟩) (loose_of le) (fun w ⟨q, h1, h2⟩ => ?_) (fun y' z' e => plain hs ((copy hd hn fG.1 fH.1 le ex ok fun q co => ?_).pairs e)) r7 F)
      · have := only_v (e ▸ (hS q).1); cases v <;> cases this
      · have := only_v (e ▸ (hS q).2); cases v <;> cases this
      · have h1 := only_v h1; have h2 := only_v h2; cases v <;> cases w <;> simp at h1 h2
      · obtain ⟨q, hq⟩ := num_pos.1 (Nat.lt_of_lt_of_le (co.2.2.1 v) (heard_le ..)); exact hv q hq
    · obtain ⟨e', o, cp⟩ := only_votes (l' := l₀) hd fG fH w' (z0 e).1 (z0 e).2 r
      exact done (deal_same (l₀ := l₀) hd hn kp e' o (fun y' e => ⟨_, h, cp y' e⟩) r7 F)
/-- **The fork, when the inputs are sent there.** -/
theorem fork_inputs (hd : 0 < d) (hn : 0 < n) (fA : (Stage.fork k G H a b).fits d stamped true) (le : G.le H ∨ H.le G) (live : ∀ b', (Stage.fork k G H a b).Live b' false)
    (rep : Rep d stamped x τ x' τ') (hl : x' l₀ = x l) (kp : Keeper n d K)
    (r : (Stage.fork k G H a b).run d n l (inputs stamped x τ) i c) {p : Fin n} (hp : c p = u) :
    Follows K (fun l' => (Stage.fork k G H a b).run d (d + 1) l' (inputs stamped x' τ')) i u := by
  obtain ⟨y, z, r, ra, rb⟩ := r
  have ra : ltail d n l a y i := ra
  have rb : ltail d n l b z c := rb
  obtain ⟨fG, fH, fa, fb, nc⟩ := fA
  have ⟨_, la, lb⟩ := fork_light live
  have F := facts hd fa fb ra rb hp
  have r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast := fun h => (nc h).2
  have exact_ : stamped = false → Exact (full x) (full x') := fun e => by subst e; exact ⟨.inl fun _ => nofun, by simpa [Rep] using rep⟩
  by_cases w : k.way = .conv
  · obtain ⟨P, rfl⟩ : ∃ P, a = some P := Option.ne_none_iff_exists'.1 fun e => (nc (.inl e)).1 w
    obtain ⟨Q, rfl⟩ : ∃ Q, b = some Q := Option.ne_none_iff_exists'.1 fun e => (nc (.inr e)).1 w
    have ho := conv_only fG w r
    obtain ⟨S, ok, hS, -⟩ := (Link.round2_conv fG w).1 r
    obtain ⟨S', ok', h'⟩ : ∃ S', (∀ c, k.net.hear = some c → c * (d + 1) < d * count S') ∧ G.gives d (d + 1) (inputs stamped x' τ' S') (y l) ∧ H.gives d (d + 1) (inputs stamped x' τ' S') (z l) := by
      cases stamped with
      | false => exact copy_one hd hn fG.1 fH.1 le (exact_ rfl) ok hS
      | true =>
        obtain ⟨T, hT⟩ := latest_copy hd hn rep
        exact ⟨T S, fun c hc => (hT S).1 c (fG.1.2.2.2 c hc).1 (ok c hc), (hT S).2 G fG.1.1 (fG.2.2.2 rfl rfl) _ hS.1, (hT S).2 H fH.1.1 (fH.2.2.2 rfl rfl) _ hS.2⟩
    exact conv_follows (l₀ := l₀) hd hn (fa P rfl) (fb Q rfl) (by simpa [w] using la P rfl) (by simpa [w] using lb Q rfl) kp ho ra rb hp
      fun i' c' r1 r2 => ⟨_, _, conv_copy fG w ok' h', r1, r2⟩
  have la : ∀ P, a = some P → P.light false := by rwa [beq_eq_false_iff_ne.2 w] at la
  have lb : ∀ P, b = some P → P.light false := by rwa [beq_eq_false_iff_ne.2 w] at lb
  have done : Deal K (fun l' => k.round2 d (d + 1) l' G H (inputs stamped x' τ')) l a b y z i u → _ := fun h =>
    h.follows (out := fun l' => (Stage.fork k G H a b).run d (d + 1) l' (inputs stamped x' τ')) hd hn fa fb la lb kp ra rb hp fun l' y' z' i' c' r r1 r2 => ⟨y', z', r, r1, r2⟩
  cases w' : k.way with
  | conv => exact absurd w' w
  | cast => exact done (deal_cast (l₀ := l₀) hd hn kp fG fH w' (says_inputs stamped x τ l) (hl ▸ says_inputs stamped x' τ' l₀) r (fun _ _ r => r) r7 F)
  | all =>
    obtain ⟨S, ok, hS⟩ := (Link.round2_all fG w').1 r
    cases stamped with
    | false =>
      obtain ⟨M, Av, h1, h2⟩ := deal_exact (k := k) (s := full x) (s' := full x') hd hn kp fG.1 fH.1 le (exact_ rfl) ok hS r7 F
      exact done ⟨M, Av, fun l' y' z' m av => (Link.round2_all fG w').2 (h1 l' y' z' m av), h2⟩
    | true =>
      obtain ⟨T, hT⟩ := latest_copy hd hn rep
      refine done (deal_copies hd hn kp le hS (fun l' y' z' e => ?_) r7 F)
      obtain ⟨m, hm⟩ := Classical.skolem.1 e
      exact (Link.round2_all fG w').2 ⟨fun j => T (S (m j)), ⟨fun c hc j => (hT _).1 c (fG.1.2.2.2 c hc).1 (ok.1 c hc _), fun e i j => congrArg T (ok.2 e (m i) (m j))⟩,
        fun j => ⟨(hT _).2 G fG.1.1 (fG.2.2.2 rfl rfl) _ (hm j).1, (hT _).2 H fH.1.1 (fH.2.2.2 rfl rfl) _ (hm j).2⟩⟩
theorem Line.light.weaken {P : Line} (h : P.light after) : P.light false := by
  cases P with
  | last _ _ => exact nofun
  | more _ _ _ => exact ⟨nofun, h.2⟩
/-- **Two separate rounds that send the same field.** -/
theorem apart_field (hd : 0 < d) (hn : 0 < n) (fA : (Stage.apart a b).fits d stamped false) (live : ∀ b', (Stage.apart a b).Live b' after)
    (kp : Keeper n d K) {R : Fin (d + 1) → (Fin (d + 1) → Vote) → Prop} (h : Holds True (fun _ => True) after l l₀ s R)
    (r : (Stage.apart a b).run d n l (heard s) i c) {p : Fin n} (hp : c p = u) :
    Follows K (fun l' i' c' => ∃ s', R l' s' ∧ (Stage.apart a b).run d (d + 1) l' (heard s') i' c') i u := by
  obtain ⟨P, rfl, lP⟩ := live true; obtain ⟨Q, rfl, lQ⟩ := live false
  have ra : P.run d n l (heard s) i := r.1
  have rb : Q.run d n l (heard s) c := r.2
  have fP := fA.1 P rfl; have fQ := fA.2 Q rfl
  -- If both lines can be followed from the same small field, we are done.
  have go : ∀ s', R l₀ s' → Holds True (· = l₀) false l l₀ i (fun l' i' => l' = l₀ ∧ P.run d (d + 1) l₀ (heard s') i') → Holds True (· = l₀) false l l₀ c (fun l' c' => l' = l₀ ∧ Q.run d (d + 1) l₀ (heard s') c') →
      Follows K (fun l' i' c' => ∃ s', R l' s' ∧ (Stage.apart (some P) (some Q)).run d (d + 1) l' (heard s') i' c') i u := fun s' hs hi hc => by
    obtain ⟨i', ⟨-, ri⟩, kp⟩ := holds_keep (M := (· = l₀)) hd hn kp rfl hi
    exact ⟨l₀, i', _, ⟨s', hs, ri, (Holds.hit (M := (· = l₀)) hc rfl hp).2⟩, .inl ⟨kp, 0, rfl, fun _ => rfl⟩⟩
  have lP' := lP.weaken; have lQ' := lQ.weaken
  have exact_ : ∀ s', R l₀ s' → Exact s s' → s' l₀ = s l → _ := fun s' hs ex e => go s' hs
    (P.begins hd hn fP lP' ra (.inl trivial) (if c : P.first = .cast then .inl ⟨c, e⟩ else .inr ⟨c, .inl ex⟩))
    (Q.begins hd hn fQ lQ' rb (.inl trivial) (if c : Q.first = .cast then .inl ⟨c, e⟩ else .inr ⟨c, .inl ex⟩))
  rcases h with h | ⟨s1, h⟩ | ⟨rfl, v, rfl, h⟩
  · by_cases fs : Filled s
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (fs l)
      obtain ⟨s', rich, e⟩ := rich_at hd hn s l₀ v
      exact exact_ s' ((h l₀ trivial).1 s' rich.1) (rich.exact hn fs) (e.trans hv.symm)
    have F : Facts l (some P) (some Q) s s i u := facts (a := some P) (b := some Q) hd (fun _ e => by cases e; exact fP) (fun _ e => by cases e; exact fQ) ra rb hp
    by_cases idle : u = none ∧ ∀ p, i p = none
    · obtain ⟨rfl, o⟩ := idle
      refine ⟨l₀, _, _, ⟨_, (h l₀ trivial).2 trivial (by simpa [Filled] using fs), P.blank fP (Nat.succ_pos d), Q.blank fQ (Nat.succ_pos d)⟩, .inl ⟨?_, 0, rfl, fun _ => rfl⟩⟩
      rw [funext o]; exact kp.blank
    have w : u = none → ∃ p, i p ≠ none := fun e => Classical.not_forall.1 fun o => idle ⟨e, o⟩
    -- The small field can be anything without blanks. It serves as `y'` and as `z'`.
    have turn : Turn K (fun _ => True) (fun u w => w = u ∧ u ≠ none) l (some P) (some Q) s s i u := by
      by_cases bc : P.first = .cast ∧ Q.first = .cast
      · refine .of_old (Machines.turn_cast (stamped := false) (t := 0) (x := fun _ => false) (τ := fun _ => 0) (x' := fun _ => false) (τ' := fun _ => 0) (l₀ := 0) trivial ⟨rfl, ?_⟩ bc.1 bc.2)
        cases u with
        | none => exact F.lead_in P rfl bc.1 (w rfl)
        | some v => rw [F.lead_out Q rfl bc.2 v rfl]; nofun
      · exact .of_old (Machines.turn_diag (stamped := false) (t := 0) (x := fun _ => false) (τ := fun _ => 0) (x' := fun _ => false) (τ' := fun _ => 0) hd hn (fun ⟨c, Q', e, c'⟩ => by cases e; exact bc ⟨c, c'⟩) (fun _ => ⟨rfl, nofun⟩) fun v e => ⟨F.value v e, fun q h h' => by rw [h] at h'; cases v <;> cases h'⟩)
    refine Deal.follows (a := some P) (b := some Q) (real := fun l' y' z' => z' = y' ∧ R l' y') hd hn (fun _ e => by cases e; exact fP) (fun _ e => by cases e; exact fQ) (fun _ e => by cases e; exact lP')
      (fun _ e => by cases e; exact lQ') kp ra rb hp ⟨_, _, fun l' y' z' _ av => ⟨funext fun j => (av j).1, (h l' trivial).1 y' fun j => (av j).2⟩, turn⟩ fun l' y' z' i' c' ⟨e, hs⟩ r1 r2 => ?_
    subst e; exact ⟨_, hs, r1, r2⟩
  · obtain ⟨m, ex, e⟩ := sample_at hd hn s1 l l₀
    exact exact_ _ (h _ fun j => ⟨m j, rfl⟩) ex (congrArg s e)
  · have start : Holds True (· = l₀) true l l₀ (only l v) fun l' s'' => l' = l₀ ∧ s'' = only l₀ v := .inr (.inr ⟨rfl, v, rfl, rfl, rfl⟩)
    refine go _ h ((P.follows (M := (· = l₀)) hd hn fP lP rfl start ra (.inl trivial)).mono rfl fun _ _ _ h => ?_) ((Q.follows (M := (· = l₀)) hd hn fQ lQ rfl start rb (.inl trivial)).mono rfl fun _ _ _ h => ?_)
    · obtain ⟨_, ⟨rfl, rfl⟩, r⟩ := h; exact ⟨rfl, r⟩
    · obtain ⟨_, ⟨rfl, rfl⟩, r⟩ := h; exact ⟨rfl, r⟩

theorem Follows.mono {out' : Fin (d + 1) → (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop} (h : Follows K out i u) (le : ∀ l' i' c', out l' i' c' → out' l' i' c') :
    Follows K out' i u := by obtain ⟨l', i', c', r, h⟩ := h; exact ⟨l', i', c', le _ _ _ r, h⟩

/-- Any phase, after a field that the small system can follow to. -/
theorem joint_field (hd : 0 < d) (hn : 0 < n) (A : Stage) (fA : A.fits d stamped false) (chain : ∀ G H, G ∈ A.guards → H ∈ A.guards → G.le H ∨ H.le G) (live : ∀ b', A.Live b' after)
    (kp : Keeper n d K) {R : Fin (d + 1) → (Fin (d + 1) → Vote) → Prop} (h : Holds True (fun _ => True) after l l₀ s R)
    (r : A.run d n l (heard s) i c) {p : Fin n} (hp : c p = u) : Follows K (fun l' i' c' => ∃ s', R l' s' ∧ A.run d (d + 1) l' (heard s') i' c') i u := by
  induction A generalizing after s R with
  | stem k G rest ih =>
    obtain ⟨y, r, r'⟩ := r
    have ⟨z, lv⟩ := stem_light live
    have := hold_step (M := fun _ => True) hd hn fA.1 trivial h z r (.inl trivial)
    exact (ih fA.2 (fun G H g h => chain G H (.tail _ g) (.tail _ h)) lv this r').mono fun _ _ _ ⟨y', ⟨s', hs, r⟩, r'⟩ => ⟨s', hs, y', r, r'⟩
  | fork k G H a b => exact fork_field hd hn fA (chain G H (.head _) (.tail _ (.head _))) live kp h r hp
  | apart a b => exact apart_field hd hn fA live kp h r hp

/-- **One phase.** If the small inputs represent the large ones and some large machine ends with `u`, a decision or nothing, then the small system can keep up with the inputs while somebody ends with `u` too, or it can trap itself. -/
theorem stage_follows (hd : 0 < d) (hn : 0 < n) {A : Stage} (fA : A.fits d stamped true) (chain : ∀ G H, G ∈ A.guards → H ∈ A.guards → G.le H ∨ H.le G) (big : d ≤ n ∨ A.light false)
    (rep : Rep d stamped x τ x' τ') (kp : Keeper n d K) (r : A.run d n l (inputs stamped x τ) i c) {p : Fin n} (hp : c p = u) :
    Follows K (fun l' => A.run d (d + 1) l' (inputs stamped x' τ')) i u := by
  by_cases live : A.Live true false ∧ A.Live false false
  case neg => exact follows_one hd hn fA big rep kp r hp (Classical.not_and_iff_not_or_not.1 live)
  have live : ∀ b', A.Live b' false := Bool.forall_bool.2 live.symm
  obtain ⟨l₀, hl⟩ := rep.leader hd hn l
  cases A with
  | stem k G rest =>
    obtain ⟨y, r, r'⟩ := r
    have ⟨z, lv⟩ := stem_light live
    have := hold_first (M := fun _ => True) hd hn fA.1 rep hl trivial r
    exact (joint_field hd hn rest fA.2 (fun G H g h => chain G H (.tail _ g) (.tail _ h)) lv kp this r' hp).mono fun _ _ _ ⟨y', r, r'⟩ => ⟨y', r, r'⟩
  | fork k G H a b => exact fork_inputs hd hn fA (chain G H (.head _) (.tail _ (.head _))) live rep hl kp r hp
  | apart a b =>
    obtain ⟨P, rfl, lP⟩ := live true; obtain ⟨Q, rfl, lQ⟩ := live false
    obtain ⟨i', ri, kp⟩ := holds_keep (M := (· = l₀)) hd hn kp rfl (P.follows_inputs hd hn (fA.1 P rfl) lP rep hl r.1)
    have rc := Holds.hit (M := (· = l₀)) (Q.follows_inputs hd hn (fA.2 Q rfl) lQ rep hl r.2) rfl hp
    exact ⟨l₀, i', _, ⟨ri, rc⟩, .inl ⟨kp, 0, rfl, fun _ => rfl⟩⟩
end Machines.Kept
