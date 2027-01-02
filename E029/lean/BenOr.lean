import CCutoff
import Published
/-!
Ben-Or's randomised algorithm (1983), in the form in which the paper treats it (CAV 2017, Table 2), proved correct for every number of machines by checking 3. The paper's theorem asks for 5.
As in Published.lean, Lean's kernel goes through everything that 3 machines can do in a phase (`decide +kernel` adds no axiom), and `coin_cutoff` gives every other number of machines.
-/
namespace Machines

/-- A round in which everybody sends to everybody. -/
def toAll (w : Net) : Link := ⟨.all, w, false⟩
/-- One phase, two rounds. Whoever hears one and the same input from more than half of all machines votes for it. Then whoever hears a vote takes it as its new input, and whoever hears none tosses a coin.
Whoever hears one and the same vote from more than half of all machines decides it. Without the coin this is the phase `voting` of Uniform Voting. -/
def benOrPhase (w w' : Net) : Stage := .stem (toAll w) ⟨1, .all⟩ (.fork (toAll w') ⟨0, .any⟩ ⟨1, .all⟩ none none)
/-- Ben-Or's algorithm. `w t` and `w' t` are the promises for the two rounds of phase `t`, and `lucky t` says whether the toss in this phase is lucky.
Then those who toss a coin get 0 if somebody heard a vote for 0, and 1 otherwise. -/
def benOr (w w' : Nat → Net) (lucky : Nat → Bool) : Algorithm where
  phase t := benOrPhase (w t) (w' t)
  stamped := false
  coins := true
  lucky := lucky
  toss a _ := decide (a = 0)

variable {n : Nat} {w w' : Nat → Net} {lucky : Nat → Bool}

theorem toAll_fits {d : Nat} {b : Bool} {v : Net} {G : Guard} (f : G.fits d b v) : (toAll v).fits d false b G := ⟨f, nofun, nofun, nofun⟩
/-- One phase, in the basic language. -/
theorem benOrPhase_run {v v' : Net} (h : ∀ c, v.hear = some c → c = 1) (h' : ∀ c, v'.hear = some c → c = 1) {l : Fin n} {a : Fin n → Bool} {i c : Fin n → Vote}
    (r : (benOrPhase v v').run 2 n l (heard (full a)) i c) : (voting v v').run 2 n (full a) i c := by
  obtain ⟨y, r, i', c', r', e, e'⟩ := r
  have fy : Guard.fits 2 true v ⟨1, .all⟩ := ⟨by decide, nofun, nofun, fun c hc => by rw [h c hc]; decide⟩
  have fi : Guard.fits 2 false v' ⟨0, .any⟩ := ⟨by decide, fun _ => rfl, nofun, fun c hc => by rw [h' c hc]; decide⟩
  exact ⟨y, (Link.round_plain (toAll_fits fy) rfl).1 r, i', c', (Link.round2_plain (toAll_fits fi) rfl).1 r', e, e'⟩

/-- What the kernel checks, for 3 machines, all inputs, and every phase whose second round is promised to hear more than half:
whoever decides `v`, everybody gets the input `v`; a lucky toss gives all the same input; and if the first round is also promised to hear more than half, then from equal inputs `v` everybody decides `v` and keeps it. -/
def BenOrFacts (v : Net) (a : Fin 3 → Bool) (i c : Fin 3 → Vote) : Prop :=
  (∀ u p, c p = some u → ∀ q, i q = some u) ∧
  (∀ q, next (fun _ => decide (level 2 3 (count fun p => i p == some false) = 0)) i q = next (fun _ => decide (level 2 3 (count fun p => i p == some false) = 0)) i 0) ∧
  (v.hear = some 1 → ∀ u, (∀ p, a p = u) → ∀ p, i p = some u ∧ c p = some u)
instance (v : Net) (a : Fin 3 → Bool) (i c : Fin 3 → Vote) : Decidable (BenOrFacts v a i c) := by unfold BenOrFacts; infer_instance
theorem ben_or_check : ∀ a ∈ each [false, true] 3, ∀ v ∈ nets 1, ∀ v' ∈ sure 1, ∀ o ∈ (voting v v').results 2 (full a), BenOrFacts v a o.1 o.2 := by decide +kernel

/-- The rules. -/
theorem benOr_legal (h : ∀ t c, (w t).hear = some c → c = 1) (h' : ∀ t c, (w' t).hear = some c → c = 1) : CoinLegal 2 (benOr w w' lucky) := by
  refine ⟨⟨fun t => ⟨toAll_fits ?_, toAll_fits ?_, toAll_fits ?_, nofun, nofun, fun _ => ⟨nofun, nofun⟩⟩, fun s t G H hG hH => ?_⟩, nofun⟩
  · refine ⟨by decide, nofun, nofun, fun c hc => ?_⟩; rw [h t c hc]; decide
  · refine ⟨by decide, fun _ => rfl, nofun, fun c hc => ?_⟩; rw [h' t c hc]; decide
  · refine ⟨by decide, nofun, nofun, fun c hc => ?_⟩; rw [h' t c hc]; decide
  · have all : ∀ G ∈ [(⟨1, .all⟩ : Guard), ⟨0, .any⟩, ⟨1, .all⟩], ∀ H ∈ [(⟨1, .all⟩ : Guard), ⟨0, .any⟩, ⟨1, .all⟩], G.le H ∨ H.le G := by simp [Guard.le, Guard.need]
    exact all G hG H hH

section
variable (h : ∀ t c, (w t).hear = some c → c = 1) (h' : ∀ t, (w' t).hear = some 1) (r : CoinRun 2 3 (benOr w w' lucky))
include h h'
/-- What happens in a phase with 3 machines. -/
theorem ben_or_step (t : Nat) :
    (∀ u p, r.decide t p = some u → ∀ q, r.input (t + 1) q = u) ∧ (lucky t = true → ∀ q, r.input (t + 1) q = r.input (t + 1) 0) ∧
      ((w t).hear = some 1 → ∀ u, (∀ p, r.input t p = u) → ∀ p, r.input (t + 1) p = u ∧ r.decide t p = some u) := by
  obtain ⟨i, s, e, lk⟩ := r.step t
  have s := (voting _ _).mem_results (by decide) (benOrPhase_run (h t) (fun c hc => by rw [h' t] at hc; cases hc; rfl) s)
  obtain ⟨f1, f2, f3⟩ := ben_or_check _ (mem_each fun p => by cases r.input t p <;> simp) _ (mem_nets (h t)) _ (mem_sure (h' t)) _ s
  have wrote : ∀ {q u}, i q = some u → r.input (t + 1) q = u := fun {q u} hq => by rw [(e q).1, hq]; rfl
  refine ⟨fun u p hp q => wrote (f1 u p hp q), fun hl q => ?_, fun hw u hu p => ⟨wrote (f3 hw u hu p).1, (f3 hw u hu p).2⟩⟩
  have same : ∀ q, r.input (t + 1) q = next (fun _ => (benOr w w' lucky).bit 2 3 i) i q := fun q => by rw [(e q).1]; exact congrArg _ (lk hl q)
  rw [same, same]; exact f2 q
/-- From phase `k` on all hear more than half in both rounds. If all inputs are `u` then, they stay so, and nobody decides anything else. -/
theorem ben_or_stays {k : Nat} (safe : ∀ t, k ≤ t → (w t).hear = some 1) {u : Bool} (hu : ∀ p, r.input k p = u) (m : Nat) : (∀ p, r.input (k + m) p = u) ∧ ∀ p, r.decide (k + m) p = some u := by
  have all : ∀ m, ∀ p, r.input (k + m) p = u := fun m => by
    induction m with
    | zero => exact hu
    | succ m ih => exact fun p => ((ben_or_step h h' r (k + m)).2.2 (safe _ (by omega)) u ih p).1
  exact ⟨all m, fun p => ((ben_or_step h h' r (k + m)).2.2 (safe _ (by omega)) u (all m) p).2⟩
/-- Agreement and termination for 3 machines need the promise for the first round only from phase 1 on. -/
theorem ben_or_three (safe : ∀ t, 1 ≤ t → (w t).hear = some 1) (good : ∃ t, lucky t = true) : ¬ CoinDisagrees 2 3 (benOr w w' lucky) ∧ ¬ CoinHangs 2 3 (benOr w w' lucky) := by
  constructor
  · rintro ⟨r, t, p, s, q, h0, h1⟩
    have never : ∀ {t p s q v}, r.decide t p = some v → t ≤ s → r.decide s q ≠ some (!v) := fun {t p s q v} hp l hq => by
      rcases Nat.eq_or_lt_of_le l with rfl | l
      · have a := (ben_or_step h h' r t).1 _ p hp 0; rw [(ben_or_step h h' r t).1 _ q hq 0] at a; cases v <;> cases a
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
        have := (ben_or_stays h h' r (k := t + 1) (fun s hs => safe s (by omega)) ((ben_or_step h h' r t).1 _ p hp) m).2 q
        rw [show t + 1 + m = t + m + 1 by omega, hq] at this; cases v <;> cases this
    rcases Nat.le_total t s with l | l
    · exact never h0 l h1
    · exact never h1 l h0
  · rintro ⟨r, p, hp⟩
    obtain ⟨t, lk⟩ := good
    have := (ben_or_stays h h' r (k := t + 1) (fun s hs => safe s (by omega)) ((ben_or_step h h' r t).2.1 lk) 0).2 p
    rw [hp] at this; cases this
end

/-- **Ben-Or's algorithm solves consensus with any number of machines**: uniform agreement, termination and non-triviality, whatever the coins do, if in every round all hear more than half of all machines
(so fewer than half may fail) and if at some time there is a lucky toss. Messages can get lost otherwise. -/
theorem ben_or (h : ∀ t, (w t).hear = some 1) (h' : ∀ t, (w' t).hear = some 1) (good : ∃ t, lucky t = true) (n : Nat) (hn : 0 < n) : CoinSolves 2 n (benOr w w' lucky) := by
  have one : ∀ {v : Nat → Net}, (∀ t, (v t).hear = some 1) → ∀ t c, (v t).hear = some c → c = 1 := fun h t c hc => by rw [h t] at hc; cases hc; rfl
  have three := ben_or_three (one h) h' (fun t _ => h t) good
  refine coin_cutoff (by decide) (benOr_legal (one h) (one h')) ⟨three.1, three.2, fun ⟨r, t, p, v, hp, no⟩ => ?_⟩ n hn (.inr fun t => ⟨nofun, nofun, nofun, nofun⟩)
  have := (ben_or_stays (one h) h' r (k := 0) (fun t _ => h t) (u := !v) (fun p => by have := no p; revert this; cases r.input 0 p <;> cases v <;> simp) t).2 p
  rw [Nat.zero_add, hp] at this; cases v <;> cases this

/-- The promises can be kept, and there are runs. Here with 1,000 machines. -/
example : CoinSolves 2 1000 (benOr (fun _ => ⟨some 1, false⟩) (fun _ => ⟨some 1, false⟩) (· == 7)) := ben_or (fun _ => rfl) (fun _ => rfl) ⟨7, rfl⟩ 1000 (by decide)

/-! ### Non-triviality has to be asked for -/

/-- **With coins, a legal algorithm can have agreement and termination and still decide a value that was nobody's input.** This is Ben-Or's algorithm when messages may get lost in the very first round.
So the third part of `CoinSolves` does not follow from the other two (without coins it holds by itself, `led_decision_was_input`). -/
theorem non_triviality_is_not_free : ∃ A : Algorithm, CoinLegal 2 A ∧ ¬ CoinDisagrees 2 3 A ∧ ¬ CoinHangs 2 3 A ∧ CoinInvents 2 3 A := by
  let w : Nat → Net := fun t => if t = 0 then ⟨none, false⟩ else ⟨some 1, false⟩
  have hw : ∀ t c, (w t).hear = some c → c = 1 := fun t c hc => by simp only [w] at hc; split at hc <;> cases hc; rfl
  have legal := benOr_legal (w := w) (w' := fun _ => ⟨some 1, false⟩) (lucky := (· == 1)) hw (fun _ c hc => by cases hc; rfl)
  refine ⟨_, legal, ?_⟩
  have three := ben_or_three (w' := fun _ => ⟨some 1, false⟩) hw (fun _ => rfl) (fun t ht => by simp only [w]; rw [if_neg (by omega)]) (lucky := (· == 1)) ⟨1, rfl⟩
  refine ⟨three.1, three.2, ?_⟩
  -- All inputs are 0. In phase 0 nobody hears anything, and all coins fall on 1. In phase 1 all hear all.
  have first : Moves 2 3 (benOr w (fun _ => ⟨some 1, false⟩) (· == 1)) 0 (fun _ => false) (fun _ => none) fun _ => true := by
    refine ⟨0, fun _ => none, fun _ => true, ⟨fun _ => none, ⟨fun _ _ => false, by simp [Link.ok, toAll, w], fun p => ?_⟩, fun _ => none, fun _ => none, ⟨fun _ _ => true, ?_, fun p => ?_⟩, rfl, rfl⟩, fun _ => rfl, nofun⟩
    · revert p; show ∀ p : Fin 3, if Way.all = .conv ∧ p ≠ 0 then (none : Vote) = none else Guard.gives 2 3 ⟨1, .all⟩ (heard (full fun _ => false) fun q => false && (Way.all != .cast || q == 0)) none; decide
    · simp only [Link.ok, toAll]; refine ⟨fun c hc _ _ => ?_, nofun, nofun⟩; cases hc; decide
    · revert p; show ∀ p : Fin 3, if Way.all = .conv ∧ p ≠ 0 then (none : Vote) = none ∧ (none : Vote) = none else Guard.gives 2 3 ⟨0, .any⟩ (heard (fun _ => (none : Vote)) fun q => true && (Way.all != .cast || q == 0)) none ∧ Guard.gives 2 3 ⟨1, .all⟩ (heard (fun _ => (none : Vote)) fun q => true && (Way.all != .cast || q == 0)) none; decide
  have second : Moves 2 3 (benOr w (fun _ => ⟨some 1, false⟩) (· == 1)) 1 (fun _ => true) (fun _ => some true) fun _ => true := by
    refine ⟨0, fun _ => some true, fun _ => true, ⟨fun _ => some true, ⟨fun _ _ => true, ?_, fun p => ?_⟩, fun _ => some true, fun _ => some true, ⟨fun _ _ => true, ?_, fun p => ?_⟩, rfl, rfl⟩, fun _ => rfl, fun _ _ => (by decide : true = decide (level 2 3 (count fun _ : Fin 3 => (some true : Vote) == some false) = 0))⟩
    · simp only [Link.ok, toAll]; refine ⟨fun c hc _ _ => ?_, nofun, nofun⟩; cases hc; decide
    · revert p; show ∀ p : Fin 3, if Way.all = .conv ∧ p ≠ 0 then some true = none else Guard.gives 2 3 ⟨1, .all⟩ (heard (full fun _ => true) fun q => true && (Way.all != .cast || q == 0)) (some true); decide
    · simp only [Link.ok, toAll]; refine ⟨fun c hc _ _ => ?_, nofun, nofun⟩; cases hc; decide
    · revert p; show ∀ p : Fin 3, if Way.all = .conv ∧ p ≠ 0 then some true = none ∧ some true = none else Guard.gives 2 3 ⟨0, .any⟩ (heard (fun _ => some true) fun q => true && (Way.all != .cast || q == 0)) (some true) ∧ Guard.gives 2 3 ⟨1, .all⟩ (heard (fun _ => some true) fun q => true && (Way.all != .cast || q == 0)) (some true); decide
  obtain ⟨D, g, t, p, -, hp⟩ := CanOne.later first (.now legal.1 second ⟨0, rfl⟩)
  obtain ⟨r, rfl, e⟩ := g.run rfl rfl
  exact ⟨r, t, p, true, hp, fun q => by rw [e]; nofun⟩
end Machines
