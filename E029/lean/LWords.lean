import Phases
import Leaders
/-! The vocabulary of the proof for the language with leaders and timestamps. As before, the large system has `n` machines and the small one `d + 1`; large fields are `y`, `z`, small ones `y'`, `z'`.
The leader of the large system is `l`, that of the small one `l'`. In every phase we may choose `l'`. -/
namespace Machines
variable {n d : Nat}

/-! ### Inputs with their times -/

/-- The times after a phase: who got a new input in phase `t` has `t + 1`. -/
def stamp {n : Nat} (t : Nat) (τ : Fin n → Nat) (i : Fin n → Vote) : Fin n → Nat := fun p => if i p = none then τ p else t + 1

/-- Small inputs represent large ones. Without timestamps every value has its share. With timestamps, for every large group there is a small one that has its share and the same latest value. -/
def Rep (d : Nat) (stamped : Bool) {n : Nat} (x : Fin n → Bool) (τ : Fin n → Nat) (x' : Fin (d + 1) → Bool) (τ' : Fin (d + 1) → Nat) : Prop :=
  if stamped then ∀ w S, Latest x τ S w → ∃ S', Latest x' τ' S' w ∧ slot d n (count S) ≤ count S' else Fits (full x) (full x')

/-- The new small inputs represent the new large ones, if the large system writes `i` in phase `t` and the small one `i'`. -/
def Keeps (d : Nat) (stamped : Bool) (t : Nat) {n : Nat} (x : Fin n → Bool) (τ : Fin n → Nat) (x' : Fin (d + 1) → Bool) (τ' : Fin (d + 1) → Nat) (i : Fin n → Vote) (i' : Fin (d + 1) → Vote) : Prop :=
  Rep d stamped (next x i) (stamp t τ i) (next x' i') (stamp t τ' i')

/-- Some `d` small machines can be heard as `d` votes for `w` and nothing else. -/
def Mostly (d : Nat) (stamped : Bool) (x' : Fin (d + 1) → Bool) (τ' : Fin (d + 1) → Nat) (w : Bool) : Prop :=
  ∃ S, d ≤ count S ∧ inputs stamped x' τ' S w = count S ∧ inputs stamped x' τ' S (!w) = 0

/-- Two small machines can decide differently: both values are decided at once, or `u` is decided while the inputs are mostly `!u`. -/
def Trap (d : Nat) (stamped : Bool) (t : Nat) (x' : Fin (d + 1) → Bool) (τ' : Fin (d + 1) → Nat) (i' c' : Fin (d + 1) → Vote) : Prop :=
  Mixed c' ∨ ∃ u, (∃ j, c' j = some u) ∧ Mostly d stamped (next x' i') (stamp t τ' i') (!u)

/-- Somebody ends with `u`. If `u` is blank, it is machine 0. -/
def Hits (c' : Fin (d + 1) → Vote) (u : Vote) : Prop := ∃ j, c' j = u ∧ (u = none → j = 0)

/-- Every group with a member has a latest value. -/
theorem latest_exists {n : Nat} (a : Fin n → Bool) (τ : Fin n → Nat) {S : Fin n → Bool} {q : Fin n} (hq : S q = true) : ∃ w, Latest a τ S w := by
  have key : ∀ L : List (Fin n), (∃ q ∈ L, S q = true) → ∃ q ∈ L, S q = true ∧ ∀ r ∈ L, S r = true → τ r < τ q ∨ (τ r = τ q ∧ (a q = false ∨ a r = true)) := fun L => by
    induction L with
    | nil => rintro ⟨q, h, _⟩; cases h
    | cons p L ih =>
      intro h
      by_cases e : ∃ q ∈ L, S q = true
      · obtain ⟨q, m, hq, top⟩ := ih e
        by_cases better : S p = true ∧ ¬ (τ p < τ q ∨ (τ p = τ q ∧ (a q = false ∨ a p = true)))
        · refine ⟨p, .head _, better.1, fun r hr hS => ?_⟩
          rcases List.mem_cons.1 hr with rfl | hr
          · right; refine ⟨rfl, ?_⟩; cases a r <;> simp
          · have h1 := top r hr hS; have h2 := better.2
            cases ha : a p <;> cases hb : a q <;> cases hc : a r <;> simp [ha, hb, hc] at h1 h2 ⊢ <;> omega
        · refine ⟨q, .tail _ m, hq, fun r hr hS => ?_⟩
          rcases List.mem_cons.1 hr with rfl | hr
          · exact Classical.byContradiction fun h => better ⟨hS, h⟩
          · exact top r hr hS
      · obtain ⟨q, m, hq⟩ := h
        rcases List.mem_cons.1 m with rfl | m
        · refine ⟨q, .head _, hq, fun r hr hS => ?_⟩
          rcases List.mem_cons.1 hr with rfl | hr
          · right; refine ⟨rfl, ?_⟩; cases a r <;> simp
          · exact absurd ⟨r, hr, hS⟩ e
        · exact absurd ⟨q, m, hq⟩ e
  obtain ⟨q, -, h, top⟩ := key (List.finRange n) ⟨q, List.mem_ofFn.2 ⟨q, rfl⟩, hq⟩
  exact ⟨a q, q, h, rfl, fun r hr => top r (List.mem_ofFn.2 ⟨r, rfl⟩) hr⟩

/-! ### Fields and lines -/

/-- The leader has the vote `u`, everybody else is blank. -/
def only {n : Nat} (l : Fin n) (u : Vote) : Fin n → Vote := fun p => if p = l then u else none

/-- What follows the fork on one side: nothing, or a line. Same as in `Stage.run`. -/
def ltail (d n : Nat) (l : Fin n) (a : Option Line) (y i : Fin n → Vote) : Prop := match a with | none => i = y | some P => P.run d n l (heard y) i

/-- The line has a guard `all` before its first leader round; the guard of a first `conv` round counts. Such a line can lose everything if both values are sent. -/
def Line.stops : Line → Bool
  | last k G => k.way != .cast && G.pred == .all
  | more k G rest => k.way != .cast && (G.pred == .all || (k.way == .all && rest.stops))

/-- Does the vote `u` help to get `v` through the first round of what follows? -/
def helps (b : Option Line) (v : Bool) (u : Vote) : Bool := match b with
  | none => u == some v
  | some (.last _ K) => if K.pred = .all then u == some v else u != none
  | some (.more _ K _) => if K.pred = .all then u == some v else u != none

/-- **What can be reached.** `s` is a large field, `R l' s'` says that the small system can get the field `s'` if its leader is `l'`. Either
1. no round so far depended on the leader, which can still be anyone in `M`, and every field without blanks can be reached, and if `s` has a blank (and `B` holds), also the blank field; or
2. `s` has at most one value, and every field made of votes in `s` can be reached with the leader `l₀`; or
3. the last round was a `conv` round, so only the leaders have something, and they have the same. -/
def Holds (B : Prop) (M : Fin (d + 1) → Prop) (after : Bool) (l : Fin n) (l₀ : Fin (d + 1)) (s : Fin n → Vote) (R : Fin (d + 1) → (Fin (d + 1) → Vote) → Prop) : Prop :=
  (∀ l', M l' → (∀ s', Filled s' → R l' s') ∧ (B → (∃ q, s q = none) → R l' fun _ => none)) ∨
  (Single s ∧ ∀ s' : Fin (d + 1) → Vote, (∀ j, ∃ q, s q = s' j) → R l₀ s') ∨
  (after = true ∧ ∃ u, s = only l u ∧ R l₀ (only l₀ u))

/-- From `f'` the line can bring `w` to everybody (see `Line.sends`): at least `d` machines have `w`, or the line never stops, somebody has `w` and at most one machine is blank. -/
def Sends (P : Line) (l' : Fin (d + 1)) (f' : Fin (d + 1) → Vote) (w : Bool) : Prop :=
  (P.first = .cast → f' l' = some w) ∧ (d ≤ num f' (some w) ∨ (P.stops = false ∧ (∃ j, f' j = some w) ∧ num f' none ≤ 1))

section
variable (stamped : Bool) (t : Nat) (x : Fin n → Bool) (τ : Fin n → Nat) (x' : Fin (d + 1) → Bool) (τ' : Fin (d + 1) → Nat)

/-- `y'` is good enough for the input side: if the large system makes `i` of `y`, the small one can keep up from `y'` (see `Good.done`). -/
def LGood (l : Fin n) (l' : Fin (d + 1)) (a : Option Line) (y i : Fin n → Vote) (y' : Fin (d + 1) → Vote) : Prop := match a with
  | none => Keeps d stamped t x τ x' τ' y y'
  | some P => ((∀ j, y' j = none) ∧ ∀ p, i p = none) ∨ (P.first = .cast ∧ y' l' = y l) ∨
      (P.first ≠ .cast ∧ (Exact y y' ∨ (Rich y y' ∧ ((∃ p, i p ≠ none) ∨ P.stops = true))))

/-- `z'` is good enough for the decision side: if a large machine ends with `u`, then a small one can (see `Ready.done`). -/
def Ready (l : Fin n) (l' : Fin (d + 1)) (b : Option Line) (z : Fin n → Vote) (u : Vote) (z' : Fin (d + 1) → Vote) : Prop := match b with
  | none => Hits z' u
  | some P => (u = none ∧ ∀ j, z' j = none) ∨ (P.first = .cast ∧ z' l' = z l) ∨
      (P.first ≠ .cast ∧ (Exact z z' ∨ (u = none ∧ P.stops = true ∧ Mixed z') ∨ (u = none ∧ Single z ∧ slot d n (num z none) ≤ num z' none) ∨
        ∃ v, u = some v ∧ (∃ j, z' j = some v) ∧ slot d n (count fun q => helps b v (z q)) ≤ count fun j => helps b v (z' j)))

/-- From `y'` and `z'` the small system can trap itself: `w` goes to all inputs and `!w` to the decisions, or both values are decided (see `Snare.done`). -/
def Snare (l' : Fin (d + 1)) (a b : Option Line) (y' z' : Fin (d + 1) → Vote) : Prop :=
  (b = none ∧ Mixed z') ∨
  ∃ w, (match a with | none => d ≤ num y' (some w) | some P => Sends P l' y' w) ∧ (match b with | none => ∃ j, z' j = some (!w) | some P => Sends P l' z' (!w))

/-- **What we want of the fork.** `Av u v`: every small machine can take the pair `(u, v)`, whatever the others take. Then, with one of the leaders in `M`,
the small system can take pairs from which it keeps up on both sides, or from which it can trap itself. -/
def Turn (M : Fin (d + 1) → Prop) (Av : Vote → Vote → Prop) (l : Fin n) (a b : Option Line) (y z i : Fin n → Vote) (u : Vote) : Prop :=
  ∃ l', M l' ∧ ∃ y' z', (∀ j, Av (y' j) (z' j)) ∧ ((LGood stamped t x τ x' τ' l l' a y i y' ∧ Ready l l' b z u z') ∨ Snare l' a b y' z')

/-- What we want of a phase, or of what is left of it. `out l' i' c'`: with the leader `l'` the small system can write new inputs `i'` and decisions `c'`. -/
def Follows (out : Fin (d + 1) → (Fin (d + 1) → Vote) → (Fin (d + 1) → Vote) → Prop) (i : Fin n → Vote) (u : Vote) : Prop :=
  ∃ l' i' c', out l' i' c' ∧ ((Keeps d stamped t x τ x' τ' i i' ∧ Hits c' u) ∨ Trap d stamped t x' τ' i' c')
end
end Machines
