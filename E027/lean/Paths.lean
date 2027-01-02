import Copy
import Sample
/-! What a small system can do along a path. -/
namespace Machines
variable {n d : Nat} {w : Net} {G : Guard}

/-- All can hear everybody, whatever the network promises. -/
theorem Guard.fits.hear_all {b : Bool} (fG : G.fits d b w) (hn : 0 < n) : w.ok d n fun _ (_ : Fin n) => true :=
  ⟨fun c hc _ => by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (fG.2.2.2 c hc).1 hn, fun _ _ _ => rfl⟩
/-- If nobody is blank, everybody together is enough for any guard. -/
theorem Guard.fits.enough {b : Bool} (fG : G.fits d b w) (hn : 0 < n) {x : Fin n → Vote} (f : Filled x) :
    G.need * n < d * (num x (some false) + num x (some true)) := by
  have sum := num_sum x
  rw [num_zero.2 f, Nat.add_zero] at sum
  rw [sum]; exact Nat.mul_lt_mul_of_pos_right fG.1 hn

/-- It is enough to get every field made of votes that occur in `y`. -/
theorem Reach.of_votes {R : (Fin (d + 1) → Vote) → Prop} {y : Fin n → Vote} (h : ∀ y' : Fin (d + 1) → Vote, (∀ j, ∃ q, y q = y' j) → R y') : Reach R y := by
  by_cases s : Single y
  · exact .inr ⟨s, h⟩
  · have mixed : Mixed y := fun v => Classical.byContradiction fun o => s ⟨v, fun q hq => o ⟨q, hq⟩⟩
    refine .inl fun y' f => h y' fun j => ?_
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (f j)
    exact hv ▸ mixed v
/-- If `R'` allows all that `R` allows, it reaches all that `R` reaches. -/
theorem Reach.mono {R R' : (Fin (d + 1) → Vote) → Prop} {y : Fin n → Vote} (h : Reach R y) (le : ∀ y', R y' → R' y') : Reach R' y :=
  h.imp (fun h y' f => le y' (h y' f)) fun h => ⟨h.1, fun y' hy' => le y' (h.2 y' hy')⟩

/-- From a good start, the small system gets as far in one round as the large one. On the inputs themselves the start has to be an exact copy. -/
theorem round_reach (hd : 0 < d) (hn : 0 < n) {b : Bool} (fG : G.fits d b w) {x y : Fin n → Vote} {x' : Fin (d + 1) → Vote} (hb : b = true → Exact x x') (st : Start x x')
    (r : round d n w G x y) : Reach (round d (d + 1) w G x') y := by
  obtain ⟨S, ok, h⟩ := r
  have of_copies (cp : Copies w G G x S x') : Reach (round d (d + 1) w G x') y := .of_votes fun y' hy' => by
    obtain ⟨m, hm⟩ := Classical.skolem.1 hy'
    exact round_iff.2 (cp m y' y' fun j => hm j ▸ ⟨h _, h _⟩)
  by_cases ex : Exact x x'
  · have no_corner q : ¬ Corner d n w G G x (S q) := fun co => by have := co.2.2.2.2; omega
    exact of_copies (copy hd hn fG fG (.inl ⟨Nat.le_refl _, .inr (.inl rfl)⟩) ex ok no_corner)
  have rich := st.resolve_right ex
  cases e : G.pred with
  | min => exact absurd (hb (fG.2.2.1 (.inl e))) ex
  | most => exact absurd (hb (fG.2.2.1 (.inr e))) ex
  | all => exact of_copies (copy_all hd hn fG fG e e rich ok)
  | any => -- all hear everybody, so both values are allowed
    refine .inl fun y' f => ⟨_, fG.hear_all (Nat.succ_pos d), fun j => ?_⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (f j)
    rw [hv]; exact ⟨fG.enough (Nat.succ_pos d) rich.1, by rw [e]; exact num_pos.2 (rich.2.1 v)⟩
/-- The same for a whole path. -/
theorem Path.reach (hd : 0 < d) (hn : 0 < n) (P : Path) {b : Bool} (f : P.fits d b) {x y : Fin n → Vote} {x' : Fin (d + 1) → Vote} (hb : b = true → Exact x x') (st : Start x x')
    (r : P.run d n x y) : Reach (P.run d (d + 1) x') y := by
  induction P generalizing b x x' with
  | last _ _ => exact round_reach hd hn f hb st r
  | more _ _ _ ih =>
    obtain ⟨z, r, s⟩ := r
    obtain ⟨z', r', st'⟩ := (round_reach hd hn f.1 hb st r).start hd hn
    exact (ih f.2 nofun st' s).mono fun _ s' => ⟨z', r', s'⟩

/-- If enough votes were heard and all of them say `v`, every guard allows `v`. -/
theorem Guard.allows_unanimous {h : Bool → Nat} {v : Bool} (enough : G.need * n < d * (h false + h true)) (only : h (!v) = 0) : G.allows d n h v := by
  refine ⟨enough, ?_⟩
  have : h false + h true ≠ 0 := fun e => by simp [e] at enough
  cases G.pred <;> cases v <;> simp at only ⊢ <;> omega
/-- If all `d + 1` machines send `v`, all can take `v`. -/
theorem round_const {b : Bool} (fG : G.fits d b w) (v : Bool) : round d (d + 1) w G (fun _ => some v) (fun _ => some v) :=
  ⟨_, fG.hear_all (Nat.succ_pos d), fun _ => Guard.allows_unanimous (fG.enough (Nat.succ_pos d) nofun) (num_zero.2 (by simp))⟩
/-- The same for a whole path. -/
theorem Path.const (P : Path) {b : Bool} (f : P.fits d b) (v : Bool) : P.run d (d + 1) (fun _ => some v) (fun _ => some v) := by
  induction P generalizing b with
  | last _ _ => exact round_const f v
  | more _ _ _ ih => exact ⟨_, round_const f.1 v, ih f.2⟩

/-- Only a value that was heard is allowed. -/
theorem Guard.allows.pos {h : Bool → Nat} {v : Bool} (a : G.allows d n h v) : 0 < h v := by
  obtain ⟨enough, a⟩ := a
  have : h false + h true ≠ 0 := fun e => by simp [e] at enough
  cases e : G.pred <;> cases v <;> simp [e] at a <;> omega
/-- Only values that were sent can be written. -/
theorem round_values {x y : Fin n → Vote} (r : round d n w G x y) {p : Fin n} {v : Bool} (h : y p = some v) : ∃ q, x q = some v := by
  obtain ⟨S, _, g⟩ := r
  have a : G.gives d n (heard x (S p)) (some v) := h ▸ g p
  exact num_pos.1 (Nat.lt_of_lt_of_le (Guard.allows.pos a) (heard_le ..))
theorem Path.values (P : Path) {x y : Fin n → Vote} (r : P.run d n x y) {p : Fin n} {v : Bool} (h : y p = some v) : ∃ q, x q = some v := by
  induction P generalizing x with
  | last _ _ => exact round_values r h
  | more _ _ _ ih => obtain ⟨z, r, s⟩ := r; obtain ⟨q, hq⟩ := ih s; exact round_values r hq

/-- A round never gets stuck. -/
theorem round_total {b : Bool} (fG : G.fits d b w) (hn : 0 < n) (x : Fin n → Vote) : ∃ y, round d n w G x y := by
  obtain ⟨u, hu⟩ := G.total d n (heard x fun _ => true)
  exact ⟨fun _ => u, _, fG.hear_all hn, fun _ => hu⟩
/-- Nothing ever gets stuck. -/
theorem Path.total (P : Path) {b : Bool} (f : P.fits d b) (hn : 0 < n) (x : Fin n → Vote) : ∃ y, P.run d n x y := by
  induction P generalizing b x with
  | last _ _ => exact round_total f hn x
  | more _ _ _ ih => obtain ⟨z, r⟩ := round_total f.1 hn x; obtain ⟨y, s⟩ := ih f.2 z; exact ⟨y, z, r, s⟩

/-- Blanks lead only to blanks. -/
theorem Path.blank_only (P : Path) {y : Fin n → Vote} (r : P.run d n (fun _ => none) y) : ∀ p, y p = none := fun p =>
  match e : y p with
  | none => rfl
  | some _ => nomatch P.values r e
/-- If all send nothing, nobody writes anything. This holds for every number of machines. -/
theorem Path.blank (P : Path) {b : Bool} (f : P.fits d b) (hn : 0 < n) : P.run d n (fun _ => none) (fun _ => none) := by
  obtain ⟨y, r⟩ := P.total f hn fun _ => none
  rwa [funext (P.blank_only r)] at r

/-- The input side keeps up from any good `y'`. -/
theorem Good.done (hd : 0 < d) (hn : 0 < n) {a : Option Path} (fa : ∀ P, a = some P → P.fits d false) {x : Fin n → Bool} {x' : Fin (d + 1) → Bool} (fit : Fits (full x) (full x'))
    {y i : Fin n → Vote} {y' : Fin (d + 1) → Vote} (r : tail d n a y i) (g : Good a x x' y y') : ∃ i', tail d (d + 1) a y' i' ∧ Fits (full (next x i)) (full (next x' i')) :=
  match a with
  | none => ⟨y', rfl, r ▸ g⟩
  | some P => (P.reach hd hn (fa P rfl) nofun g r).keep hd hn fit
end Machines
