import Wants
import Stays
/-! One whole phase. -/
namespace Machines
variable {n d : Nat} {x : Fin n → Bool} {x' : Fin (d + 1) → Bool} {i c : Fin n → Vote}

/-- Within one phase all guards can be compared. -/
def Phase.ordered (A : Phase) : Prop := ∀ G H, G ∈ A.guards → H ∈ A.guards → G.le H ∨ H.le G

/-! ### With any number of machines -/
variable {w : Net} {G H : Guard} {a : Option Path} {f : Bool} {s y z : Fin n → Vote} {p : Fin n} {v : Bool}

/-- A round that fills two fields fills the first one. -/
theorem round2.fst (r : round2 d n w G H s y z) : round d n w G s y := let ⟨S, ok, h⟩ := r; ⟨S, ok, fun p => (h p).1⟩
/-- The order of the two fields does not matter. -/
theorem round2.swap (r : round2 d n w G H s y z) : round2 d n w H G s z y := let ⟨S, ok, h⟩ := r; ⟨S, ok, fun p => (h p).symm⟩
/-- A second field can always be filled from the same messages. -/
theorem round.other (r : round d n w G s y) (H : Guard) : ∃ z, round2 d n w G H s y z := by
  obtain ⟨S, ok, h⟩ := r
  obtain ⟨z, hz⟩ := Classical.skolem.1 fun p => H.total d n (heard s (S p))
  exact ⟨z, S, ok, fun p => ⟨h p, hz p⟩⟩

/-- An end of a phase never gets stuck. Without a path it is `u`: the field just filled, or nothing at all. -/
theorem end_total (fa : ∀ P, a = some P → P.fits d f) (hn : 0 < n) (s u : Fin n → Vote) : ∃ i, match a with | none => i = u | some P => P.run d n s i := by
  cases a with
  | none => exact ⟨u, rfl⟩
  | some P => exact P.total (fa P rfl) hn s
/-- Only values that were sent can be written at an end. -/
theorem end_values {u : Fin n → Vote} (r : match a with | none => i = u | some P => P.run d n s i) (hu : ∀ {p v}, u p = some v → ∃ q, s q = some v) (h : i p = some v) : ∃ q, s q = some v := by
  cases a with
  | none => exact hu (r ▸ h)
  | some P => exact P.values r h

/-- Every phase can be run from every input. -/
theorem Phase.total (A : Phase) {f : Bool} (fA : A.fits d f) (hn : 0 < n) (x : Fin n → Vote) : ∃ i c, A.run d n x i c := by
  induction A generalizing f x with
  | stem w G rest ih =>
    obtain ⟨y, ry⟩ := (Path.last w G).total fA.1 hn x; obtain ⟨i, c, r⟩ := ih fA.2 y
    exact ⟨i, c, y, ry, r⟩
  | fork w G H a b =>
    obtain ⟨y, ry⟩ := (Path.last w G).total fA.1 hn x; obtain ⟨z, r⟩ := round.other ry H
    obtain ⟨i, ri⟩ := end_total fA.2.2.1 hn y y; obtain ⟨c, rc⟩ := end_total fA.2.2.2 hn z z
    exact ⟨i, c, y, z, r, ri, rc⟩
  | apart a b =>
    obtain ⟨i, ri⟩ := end_total fA.1 hn x fun _ => none; obtain ⟨c, rc⟩ := end_total fA.2 hn x fun _ => none
    exact ⟨i, c, ri, rc⟩
/-- Only values that were sent can be written or decided. -/
theorem Phase.values (A : Phase) (r : A.run d n s i c) (h : i p = some v ∨ c p = some v) : ∃ q, s q = some v := by
  induction A generalizing s with
  | stem w G rest ih => obtain ⟨y, ry, r⟩ := r; obtain ⟨q, hq⟩ := ih r; exact round_values ry hq
  | fork w G H a b =>
    obtain ⟨y, z, r, ri, rc⟩ := r
    rcases h with h | h
    · obtain ⟨q, hq⟩ := end_values ri (⟨_, ·⟩) h; exact round_values r.fst hq
    · obtain ⟨q, hq⟩ := end_values rc (⟨_, ·⟩) h; exact round_values r.swap.fst hq
  | apart a b => exact h.elim (end_values r.1 nofun) (end_values r.2 nofun)
/-- If all inputs are `v`, nothing but `v` is written or decided. -/
theorem Phase.valid (A : Phase) {v : Bool} (r : A.run d n (fun _ => some v) i c) : ∀ p, (i p = some v ∨ i p = none) ∧ (c p = some v ∨ c p = none) := by
  intro p; have only : ∀ u, i p = some u ∨ c p = some u → some v = some u := fun _ h => (A.values r h).choose_spec
  cases h : i p <;> cases h' : c p <;> grind

/-! ### With `d + 1` machines -/
variable {s' : Fin (d + 1) → Vote} {R : (Fin (d + 1) → Vote) → Prop}

/-- What can be reached in the first round of a fork can be carried on to the end. -/
theorem tail_reach (hd : 0 < d) (hn : 0 < n) (fa : ∀ P, a = some P → P.fits d false) (h : Reach R y) (r : tail d n a y i) : Reach (fun i' => ∃ y', R y' ∧ tail d (d + 1) a y' i') i := by
  cases a with
  | none => cases r; exact h.imp (fun h y' f => ⟨y', h y' f, rfl⟩) (.imp_right fun h y' o => ⟨y', h y' o, rfl⟩)
  | some P =>
    obtain ⟨y', ry, st⟩ := h.start hd hn
    exact (P.reach hd hn (fa P rfl) nofun st r).imp (fun h i' f => ⟨y', ry, h i' f⟩) (.imp_right fun h i' o => ⟨y', ry, h i' o⟩)
/-- One of two separate ends: what a path makes of `s`, or else nothing. Same as in `Phase.run`. -/
def side (d n : Nat) (a : Option Path) (s i : Fin n → Vote) : Prop := match a with | none => i = fun _ => none | some P => P.run d n s i
/-- At a separate end the small system keeps up. -/
theorem side_reach (hd : 0 < d) (hn : 0 < n) (fa : ∀ P, a = some P → P.fits d f) (ex : f = true → Exact s s') (st : Start s s') (r : side d n a s i) : Reach (side d (d + 1) a s') i := by
  cases a with
  | none => cases r; exact .inr ⟨⟨true, nofun⟩, fun _ h => funext fun j => (h j).choose_spec.symm⟩
  | some P => exact P.reach hd hn (fa P rfl) ex st r
/-- Where both values were written, the small system can write both. -/
theorem Reach.mixed (hd : 0 < d) (hn : 0 < n) (h : Reach R c) (hc : Mixed c) : ∃ c', R c' ∧ Mixed c' := by
  obtain ⟨c', _, m, _⟩ := exists_fit hd hn (fun _ => true) true
  rcases h with h | ⟨⟨v, h⟩, _⟩
  · exact ⟨full c', h _ fun _ => nofun, m⟩
  · obtain ⟨q, hq⟩ := hc v; exact absurd hq (h q)

/-- **After the stem the small system holds a matching field again.** So whatever is claimed about a phase, it is enough to show it for a fork and for two separate ends, from any matching field.
There `back` turns what the small system can do into a run of the whole phase. -/
theorem Phase.follow (hd : 0 < d) (hn : 0 < n) {goal : Prop} {A : Phase} (fA : A.fits d true) (oA : A.ordered) (fit : Fits (full x) (full x')) (r : A.run d n (full x) i c)
    (fork : ∀ {f w a b s y z} {s' : Fin (d + 1) → Vote} (G H), G.fits d f w → H.fits d f w → G.le H ∨ H.le G → (∀ P, a = some P → P.fits d false) → (∀ P, b = some P → P.fits d false) →
      (f = true → Exact s s') → Start s s' → round2 d n w G H s y z → tail d n a y i → tail d n b z c →
      (back : ∀ {i' c'}, (∃ y' z', round2 d (d + 1) w G H s' y' z' ∧ tail d (d + 1) a y' i' ∧ tail d (d + 1) b z' c') → A.run d (d + 1) (full x') i' c') → goal)
    (apart : ∀ {R Q}, Reach R i → Reach Q c → (back : ∀ {i' c'}, R i' ∧ Q c' → A.run d (d + 1) (full x') i' c') → goal) : goal := by
  have ex : Exact (full x) (full x') := ⟨.inl fun _ => nofun, fit⟩
  suffices ∀ (B : Phase) {f s} {s' : Fin (d + 1) → Vote}, B.fits d f → B.ordered → (f = true → Exact s s') → Start s s' → B.run d n s i c →
      (∀ {i' c'}, B.run d (d + 1) s' i' c' → A.run d (d + 1) (full x') i' c') → goal from this A fA oA (fun _ => ex) (.inr ex) r id
  intro B f s s' fB oB ex st r back
  induction B generalizing f s s' with
  | stem w G rest ih =>
    obtain ⟨y, ry, r⟩ := r
    obtain ⟨y', ry', st⟩ := (round_reach hd hn fB.1 ex st ry).start hd hn
    exact ih fB.2 (fun G H g h => oB G H (.tail _ g) (.tail _ h)) nofun st r fun r' => back ⟨y', ry', r'⟩
  | fork w G H a b =>
    obtain ⟨y, z, r, ri, rc⟩ := r
    exact fork G H fB.1 fB.2.1 (oB G H (.head _) (.tail _ (.head _))) fB.2.2.1 fB.2.2.2 ex st r ri rc back
  | apart a b => exact apart (side_reach hd hn fB.1 ex st r.1) (side_reach hd hn fB.2 ex st r.2) back

/-- The small system keeps up with the inputs. -/
theorem phase_inputs (hd : 0 < d) (hn : 0 < n) {A : Phase} (fA : A.fits d true) (oA : A.ordered) (fit : Fits (full x) (full x')) (r : A.run d n (full x) i c) :
    ∃ i' c', A.run d (d + 1) (full x') i' c' ∧ Fits (full (next x i)) (full (next x' i')) := by
  refine Phase.follow hd hn fA oA fit r (fun G H fG _ _ fa fb ex st r ri _ back => ?_) fun ri rc back => ?_
  · obtain ⟨i', ⟨y', ry, ri'⟩, fi⟩ := (tail_reach hd hn fa (round_reach hd hn fG ex st r.fst) ri).keep hd hn fit
    obtain ⟨z', r'⟩ := ry.other H; obtain ⟨c', rc'⟩ := end_total fb d.succ_pos z' z'
    exact ⟨i', c', back ⟨y', z', r', ri', rc'⟩, fi⟩
  · obtain ⟨i', ri', fi⟩ := ri.keep hd hn fit; obtain ⟨c', rc', _⟩ := rc.start hd hn
    exact ⟨i', c', back ⟨ri', rc'⟩, fi⟩
/-- The same while somebody decides `v`. -/
theorem phase_wants (hd : 0 < d) (hn : 0 < n) {A : Phase} (fA : A.fits d true) (oA : A.ordered) (fit : Fits (full x) (full x')) (r : A.run d n (full x) i c) {p : Fin n} {v : Bool} (hp : c p = some v) :
    ∃ i' c', A.run d (d + 1) (full x') i' c' ∧ Fits (full (next x i)) (full (next x' i')) ∧ ∃ j, c' j = some v := by
  refine Phase.follow hd hn fA oA fit r (fun G H fG fH le fa fb ex st r ri rc back => ?_) fun ri rc back => ?_
  · obtain ⟨i', c', r', h⟩ := fork_wants hd hn fG fH le fa fb ex st fit r ri rc hp
    exact ⟨i', c', back r', h⟩
  · obtain ⟨i', ri', fi⟩ := ri.keep hd hn fit
    exact ⟨i', fun _ => some v, back ⟨ri', rc.elim (fun h => h _ fun _ => nofun) fun h => h.2 _ fun _ => ⟨p, hp⟩⟩, fi, 0, rfl⟩
/-- Two different decisions in one phase. -/
theorem phase_both (hd : 0 < d) (hn : 0 < n) {A : Phase} (fA : A.fits d true) (oA : A.ordered) (fit : Fits (full x) (full x')) (r : A.run d n (full x) i c) (hc : Mixed c) :
    ∃ i' c', A.run d (d + 1) (full x') i' c' ∧ Mixed c' := by
  refine Phase.follow hd hn fA oA fit r (fun G H _ fH _ fa fb ex st r _ rc back => ?_) fun ri rc back => ?_
  · obtain ⟨c', ⟨z', rz, rc'⟩, m⟩ := (tail_reach hd hn fb (round_reach hd hn fH ex st r.swap.fst) rc).mixed hd hn hc
    obtain ⟨y', r'⟩ := rz.other G; obtain ⟨i', ri'⟩ := end_total fa d.succ_pos y' y'
    exact ⟨i', c', back ⟨y', z', r'.swap, ri', rc'⟩, m⟩
  · obtain ⟨c', rc', m⟩ := rc.mixed hd hn hc; obtain ⟨i', ri', _⟩ := ri.start hd hn
    exact ⟨i', c', back ⟨ri', rc'⟩, m⟩
/-- Somebody stays undecided. -/
theorem phase_stays (hd : 0 < d) (hn : 0 < n) {A : Phase} (fA : A.fits d true) (oA : A.ordered) (fit : Fits (full x) (full x')) (r : A.run d n (full x) i c) {p : Fin n} (hp : c p = none) :
    Escapes (A.run d (d + 1) (full x')) (next x i) x' := by
  refine Phase.follow hd hn fA oA fit r (fun G H fG fH le fa fb ex st r ri rc back => ?_) fun ri rc back => ?_
  · rcases fork_stays hd hn fG fH le fa fb ex st fit r ri rc hp with ⟨i', c', r', h⟩ | ⟨i', c', r', h⟩ | ⟨v, ⟨i₁, c₁, r₁, h₁⟩, i₂, c₂, r₂, h₂⟩
    · exact .inl ⟨i', c', back r', h⟩
    · exact .inr (.inl ⟨i', c', back r', h⟩)
    · exact .inr (.inr ⟨v, ⟨i₁, c₁, back r₁, h₁⟩, i₂, c₂, back r₂, h₂⟩)
  · obtain ⟨i', ri', fi⟩ := ri.keep hd hn fit
    rcases rc with h | ⟨_, h⟩
    · obtain ⟨c', _, m, _⟩ := exists_fit hd hn x true
      exact .inr (.inl ⟨i', full c', back ⟨ri', h _ fun _ => nofun⟩, m⟩)
    · exact .inl ⟨i', fun _ => none, back ⟨ri', h _ fun _ => ⟨p, hp⟩⟩, fi, rfl⟩
end Machines
