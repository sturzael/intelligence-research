import Cutoff
import Examples
/-!
Where `cutoff` has something to say. Lean 4.24.0, no Mathlib.

* For every `d ≥ 2` some legal algorithm solves consensus with `d + 1` machines, and with every other number. So `cutoff` is never empty there.
* For `d = 1` no legal algorithm does: every guard takes any value it hears, so two machines can stay split for ever. The paper also asks for `d ≥ 2`.
-/
namespace Machines
variable {d n : Nat}

/-- Two phases in turn. First all hear the same machines and take the smallest input they heard. Then everybody decides if it heard only one value. -/
def settle (d t : Nat) : Phase :=
  if t % 2 = 0 then .apart (some (.last ⟨some (d - 1), true⟩ ⟨d - 1, .min⟩)) none else .apart none (some (.last ⟨some (d - 1), false⟩ ⟨d - 1, .all⟩))

/-- It follows the rules of the language. -/
theorem settle_legal (hd : 2 ≤ d) : Legal d (settle d) := by
  have all_guards : ∀ t G, G ∈ (settle d t).guards → G = ⟨d - 1, .all⟩ ∨ G = ⟨d - 1, .min⟩ := by
    intro t G; unfold settle; split <;> simp [Phase.guards, Path.guards] <;> grind
  refine ⟨fun t => by unfold settle; split <;> simp [Phase.fits, Path.fits, Guard.fits, Guard.need] <;> omega, fun s t G H hG hH => ?_⟩
  rcases all_guards s G hG with rfl | rfl <;> rcases all_guards t H hH with rfl | rfl <;> simp [Guard.le, Guard.need]

/-- In the first kind of phase nobody decides, all get the same input, and equal inputs stay. -/
theorem settle_even (r : Run d n (settle d)) {t : Nat} (ht : t % 2 = 0) :
    (∀ p, r.decide t p = none) ∧ (∀ p q, r.input (t + 1) p = r.input (t + 1) q) ∧ ∀ v, (∀ q, r.input t q = v) → ∀ p, r.input (t + 1) p = v := by
  obtain ⟨i, h, new⟩ := r.step t
  rw [settle, if_pos ht] at h
  obtain ⟨⟨S, ok, h⟩, e⟩ := h
  have share p := ok.1 _ rfl p
  have new p : r.input (t + 1) p = decide (∀ q, S p q = true → r.input t q = true) := by
    rw [new p, (min_gives (share p)).mp (h p)]; rfl
  refine ⟨fun p => by rw [e], fun p q => by rw [new, new, ok.2 rfl p q], fun v hv p => ?_⟩
  rw [new p]; cases v <;> simp [hv, exists_of_share (share p)]

/-- In the second kind, equal inputs stay and are decided by everybody. -/
theorem settle_odd (r : Run d n (settle d)) {t : Nat} (ht : t % 2 = 1) {v : Bool} (hv : ∀ q, r.input t q = v) (p : Fin n) :
    r.input (t + 1) p = v ∧ r.decide t p = some v := by
  obtain ⟨_, h, new⟩ := r.step t
  rw [settle, if_neg (by omega)] at h
  obtain ⟨rfl, S, ok, h⟩ := h
  exact ⟨by rw [new p]; exact hv p, ((all_gives (ok.1 _ rfl p)).mp (h p) v).mpr fun q _ => hv q⟩

/-- It solves consensus with any number of machines. -/
theorem settle_solves (d n : Nat) : Solves d n (settle d) := by
  have half (t : Nat) : t % 2 = 0 ∨ t % 2 = 1 := by omega
  have same (r : Run d n (settle d)) (p : Fin n) (t : Nat) : ∀ q, r.input (t + 1) q = r.input 1 p := by
    induction t with
    | zero => exact fun q => (settle_even r rfl).2.1 q p
    | succ t ih => exact (half (t + 1)).elim (fun e => (settle_even r e).2.2 _ ih) fun e q => (settle_odd r e ih q).1
  have only (r : Run d n (settle d)) (p : Fin n) (t q u) (h : r.decide t q = some u) : u = r.input 1 p := by
    rcases half t with e | e
    · simp [(settle_even r e).1] at h
    · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      simpa [(settle_odd r e (same r p t) q).2, eq_comm] using h
  exact ⟨fun ⟨r, t, p, s, q, h0, h1⟩ => Bool.noConfusion ((only r p t p _ h0).trans (only r p s q _ h1).symm),
    fun ⟨r, p, h⟩ => by have := (settle_odd r (t := 1) rfl (same r p 0) p).2; simp [h] at this⟩

/-- So for every `d ≥ 2` there is something for `cutoff` to work on. -/
theorem cutoff_not_empty (d : Nat) (hd : 2 ≤ d) : ∃ A, Legal d A ∧ Solves d (d + 1) A ∧ ∀ n, Solves d n A :=
  ⟨_, settle_legal hd, settle_solves _ _, settle_solves d⟩

/-! ### `d = 1` -/
variable {w : Net} {G : Guard} {b : Bool} {A : Nat → Phase}

/-- Both values occur, or nothing was written. -/
def Split (x : Fin (1 + 1) → Vote) : Prop := Mixed x ∨ ∀ j, x j = none

/-- With `d = 1` the only guard is `any` with share 0. So it is allowed on every field. -/
theorem Guard.fits.only_any (f : G.fits 1 b w) : G.pred = .any ∧ G.fits 1 false w :=
  have any := f.2.1 (Nat.lt_one_iff.1 f.1)
  ⟨any, f.1, f.2.1, by simp [any], f.2.2.2⟩

/-- A path from a field with both values can end with both values, or with nothing. -/
theorem path_split {a : Option Path} (f : ∀ P, a = some P → P.fits 1 b) {s : Fin (1 + 1) → Vote} (m : Mixed s) :
    (∃ y, tail 1 (1 + 1) a s y ∧ Split y) ∧ ∃ y, side 1 (1 + 1) a s y ∧ Split y := by
  cases a with
  | none => exact ⟨⟨s, rfl, .inl m⟩, _, rfl, .inr fun _ => rfl⟩
  | some P =>
    have g : P.fits 1 false := by
      have := f P rfl
      cases P with
      | last => exact (Guard.fits.only_any this).2
      | more => exact ⟨(Guard.fits.only_any this.1).2, this.2⟩
    exact ⟨P.mixed Nat.one_pos g m, P.mixed Nat.one_pos g m⟩

/-- The same for a whole phase: new inputs and decisions both end up split. -/
theorem Phase.can_split (P : Phase) (f : P.fits 1 b) {s : Fin (1 + 1) → Vote} (m : Mixed s) : ∃ i c, P.run 1 (1 + 1) s i c ∧ Split i ∧ Split c := by
  induction P generalizing b s with
  | stem w G rest ih =>
    obtain ⟨y, r, m | e⟩ := round_mixed Nat.one_pos f.1.only_any.2 m
    · obtain ⟨i, c, r', h⟩ := ih f.2 m; exact ⟨i, c, ⟨y, r, r'⟩, h⟩
    · cases (funext e : y = fun _ => none)
      obtain ⟨i, c, r'⟩ := rest.total f.2 (Nat.succ_pos 1) fun _ => none
      have blank {j v} (h : i j = some v ∨ c j = some v) : False := nomatch (rest.values r' h).choose_spec
      exact ⟨i, c, ⟨_, r, r'⟩, .inr fun _ => Option.eq_none_iff_forall_ne_some.2 fun _ h => blank (.inl h),
        .inr fun _ => Option.eq_none_iff_forall_ne_some.2 fun _ h => blank (.inr h)⟩
  | fork w G H a c =>
    have m' : Mixed fun j : Fin (1 + 1) => some (j == 0) := fun | false => ⟨1, rfl⟩ | true => ⟨0, rfl⟩
    have any {K : Guard} (k : K.fits 1 b w) : ∀ v, K.gives 1 (1 + 1) (heard s fun _ => true) (some v) :=
      (K.gives_two k.1 m (by have := k.1; have := num_pos.2 (m true); omega)).1 k.only_any.1
    obtain ⟨⟨i, hi, si⟩, -⟩ := path_split f.2.2.1 m'; obtain ⟨⟨c, hc, sc⟩, -⟩ := path_split f.2.2.2 m'
    exact ⟨i, c, ⟨_, _, round2_all f.1 fun j => ⟨any f.1 _, any f.2.1 _⟩, hi, hc⟩, si, sc⟩
  | apart a c =>
    obtain ⟨-, i, hi, si⟩ := path_split f.1 m; obtain ⟨-, c, hc, sc⟩ := path_split f.2 m
    exact ⟨i, c, ⟨hi, hc⟩, si, sc⟩

/-- **With `d = 1` there is nothing for `cutoff` to work on.** From different inputs two machines can decide differently or never decide. -/
theorem one_share_never_solves (legal : Legal 1 A) : ¬ Solves 1 (1 + 1) A := fun ⟨agree, ends⟩ => by
  obtain ⟨r, -, h⟩ := Run.build (A := A) (I := fun _ a => Mixed (full a)) (D := fun _ => Split) (a := fun j => j == 0) (fun | false => ⟨1, rfl⟩ | true => ⟨0, rfl⟩)
    fun k a m => by
      obtain ⟨i, c, r, mi | e, sc⟩ := (A k).can_split (legal.1 k) m
      · exact ⟨i, c, r, fun v => (mi v).imp fun j h => by simp [full, next, h], sc⟩
      · exact ⟨i, c, r, by rw [funext e]; exact m, sc⟩
  by_cases e : ∃ t, Mixed (r.decide t)
  · obtain ⟨t, m⟩ := e; obtain ⟨p, hp⟩ := m false; obtain ⟨q, hq⟩ := m true; exact agree ⟨r, t, p, t, q, hp, hq⟩
  · exact ends ⟨r, 0, fun t => (h t).resolve_left (fun m => e ⟨t, m⟩) 0⟩

end Machines
