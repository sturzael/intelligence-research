/-!
# When does a loop that edits its own editor beat a fixed editor?

Objects are themselves editors: `edit e x` is what editor `e` makes of object `x`.
* `fixed edit e n` : start from `e` and let the ORIGINAL editor `e` edit it `n` times.
* `self edit e n`  : start from `e` and let each version edit ITSELF, `n` times.
Both loops use the same number of edits.
-/
namespace Editor
variable {X : Type _}

/-- `n` rounds of editing, always by the original editor. -/
def fixed (edit : X → X → X) (e : X) : Nat → X
  | 0 => e
  | n + 1 => edit e (fixed edit e n)

/-- `n` rounds of editing, each round done by the current version on itself. -/
def self (edit : X → X → X) (e : X) : Nat → X
  | 0 => e
  | n + 1 => edit (self edit e n) (self edit e n)

/-! ## A1. The qualitative law: the first self-edit decides -/

/-- If better editors give better results, better inputs give better results, and the FIRST
self-edit does no harm, then self-editing is never behind the fixed editor.  (`le` is any
reflexive, transitive "at most as good as".  No other edit has to be assumed harmless.) -/
theorem self_beats_fixed (le : X → X → Prop) (refl : ∀ x, le x x)
    (trans : ∀ x y z, le x y → le y z → le x z) (edit : X → X → X)
    (mono : ∀ e e' x x', le e e' → le x x' → le (edit e x) (edit e' x'))
    (e : X) (first : le e (edit e e)) (n : Nat) :
    le (fixed edit e n) (self edit e n) := by
  have step : ∀ n, le (self edit e n) (self edit e (n + 1)) := by
    intro n
    induction n with
    | zero => exact first
    | succ n ih => exact mono _ _ _ _ ih ih
  have start : ∀ n, le e (self edit e n) := by
    intro n
    induction n with
    | zero => exact refl e
    | succ n ih => exact trans _ _ _ ih (step n)
  induction n with
  | zero => exact refl e
  | succ n ih => exact mono _ _ _ _ (start n) ih

/-- The mirror image: if the first self-edit does NOT improve the editor, self-editing is never
ahead.  So in a monotone world where any two objects compare, the first self-edit tells you
which loop to run. -/
theorem fixed_beats_self (le : X → X → Prop) (refl : ∀ x, le x x)
    (trans : ∀ x y z, le x y → le y z → le x z) (edit : X → X → X)
    (mono : ∀ e e' x x', le e e' → le x x' → le (edit e x) (edit e' x'))
    (e : X) (first : le (edit e e) e) (n : Nat) :
    le (self edit e n) (fixed edit e n) :=
  self_beats_fixed (fun a b => le b a) refl (fun _ _ _ h k => trans _ _ _ k h) edit
    (fun _ _ _ _ h k => mono _ _ _ _ h k) e first n

/-- None of the three hypotheses of `self_beats_fixed` can be dropped.  Three worlds with three
objects `0 < 1 < 2`, each breaking exactly one hypothesis, in which self-editing falls strictly
behind: (1) the first self-edit harms; (2) results are not monotone in the editor;
(3) results are not monotone in the object. -/
theorem every_hypothesis_is_needed :
    (∃ (edit : Fin 3 → Fin 3 → Fin 3) (e : Fin 3) (n : Nat),
      (∀ a a' x, a ≤ a' → edit a x ≤ edit a' x) ∧ (∀ a x x', x ≤ x' → edit a x ≤ edit a x') ∧
      ¬ e ≤ edit e e ∧ self edit e n < fixed edit e n) ∧
    (∃ (edit : Fin 3 → Fin 3 → Fin 3) (e : Fin 3) (n : Nat),
      (∀ a x x', x ≤ x' → edit a x ≤ edit a x') ∧ e ≤ edit e e ∧
      self edit e n < fixed edit e n) ∧
    (∃ (edit : Fin 3 → Fin 3 → Fin 3) (e : Fin 3) (n : Nat),
      (∀ a a' x, a ≤ a' → edit a x ≤ edit a' x) ∧ e ≤ edit e e ∧
      self edit e n < fixed edit e n) :=
  ⟨⟨fun e _ => if e = 2 then 1 else 0, 2, 2, by decide⟩,
   ⟨fun e x => if e = 0 ∧ x < 2 then x + 1 else x, 0, 2, by decide⟩,
   ⟨fun e x => if x = 0 then 1 else if x = 1 then (if e = 0 then 1 else 2) else 0, 0, 3,
    by decide⟩⟩

/-! ## A2. The gap has no bound -/

/-- World of numbers where editor `e` adds `e`.  From `1`, after `n` edits the fixed editor has
made `n + 1` and the self-editor `2 ^ n`. -/
theorem adding_world (n : Nat) :
    fixed (fun e x : Nat => x + e) 1 n = n + 1 ∧ self (fun e x : Nat => x + e) 1 n = 2 ^ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    exact ⟨congrArg (· + 1) ih.1, by rw [self, ih.2, Nat.pow_succ, Nat.mul_two]⟩

/-- So self-editing can lead by more than any `K` you name. -/
theorem gap_unbounded (K : Nat) :
    ∃ n, fixed (fun e x : Nat => x + e) 1 n + K < self (fun e x : Nat => x + e) 1 n := by
  refine ⟨K + 3, ?_⟩
  rw [(adding_world _).1, (adding_world _).2, Nat.pow_add]
  have : K < 2 ^ K := Nat.lt_two_pow_self
  omega

/-! ## A3. Improving the score you select on is not enough

Three objects `0, 1, 2`; the number is the SOLVING score.  One rule for both worlds below:
an editor of skill `k` lifts by one point any object that scores below `k`, and leaves the rest
alone.  The worlds differ only in which skill goes with which object. -/

/-- The common rule. -/
def lift (skill : Fin 3 → Nat) (e x : Fin 3) : Fin 3 :=
  if x.val < skill e ∧ x < 2 then x + 1 else x

/-- Editing skill is LOST as solving improves. -/
def lossy (x : Fin 3) : Nat := if x = 0 then 2 else 0
/-- Editing skill RISES with solving. -/
def coupled (x : Fin 3) : Nat := if x = 0 then 1 else 2

/-- In the lossy world no edit by any editor ever lowers a solving score, the very first edit
raises it, and still self-editing ends strictly worse at solving from the second edit on. -/
theorem skill_must_carry_over :
    (∀ e x, x ≤ lift lossy e x) ∧ 0 < lift lossy 0 0 ∧
    ∀ n, 2 ≤ n → self (lift lossy) 0 n < fixed (lift lossy) 0 n := by
  refine ⟨by decide, by decide, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have both : self (lift lossy) 0 (m + 2) = 1 ∧ fixed (lift lossy) 0 (m + 2) = 2 := by
    clear hn
    induction m with
    | zero => decide
    | succ m ih => rw [self, fixed, ih.1, ih.2]; decide
  rw [both.1, both.2]; decide

/-- Same rule, but better solvers are better editors: self-editing wins from the second edit. -/
theorem skill_carried_over :
    (∀ x y, x ≤ y → coupled x ≤ coupled y) ∧
    ∀ n, 2 ≤ n → fixed (lift coupled) 0 n < self (lift coupled) 0 n := by
  refine ⟨by decide, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have both : self (lift coupled) 0 (m + 2) = 2 ∧ fixed (lift coupled) 0 (m + 2) = 1 := by
    clear hn
    induction m with
    | zero => decide
    | succ m ih => rw [self, fixed, ih.1, ih.2]; decide
  rw [both.1, both.2]; decide

/-- Three objects are the fewest possible: with two, if no edit lowers the solving score then
self-editing is never behind. -/
theorem two_objects_are_too_few (edit : Bool → Bool → Bool) (solve : Bool → Nat)
    (safe : ∀ e x, solve x ≤ solve (edit e x)) (e : Bool) (n : Nat) :
    solve (fixed edit e n) ≤ solve (self edit e n) := by
  by_cases h : edit e e = e
  · have stay : ∀ n, fixed edit e n = e ∧ self edit e n = e := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih => rw [fixed, self, ih.1, ih.2]; exact ⟨h, h⟩
    rw [(stay n).1, (stay n).2]; exact Nat.le_refl _
  · have top : ∀ y, solve y ≤ solve (edit e e) := fun y => by
      have : y = e ∨ y = edit e e := by revert h; cases y <;> cases e <;> cases edit _ _ <;> decide
      cases this with
      | inl q => rw [q]; exact safe e e
      | inr q => rw [q]; exact Nat.le_refl _
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      refine Nat.le_trans (top _) ?_
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => exact Nat.le_trans ih (safe _ _)

/-- The general reason.  Suppose the new solving score depends only on the editor's skill and
the object's solving score, increasingly in both, and the first self-edit does not lower the
solving score.  If in addition BETTER SOLVERS ARE BETTER EDITORS (`carry`), self-editing is never
behind at solving.  The lossy world satisfies everything here except `carry`. -/
theorem carry_over_suffices (solve skill : X → Nat) (edit : X → X → X) (g : Nat → Nat → Nat)
    (result : ∀ e x, solve (edit e x) = g (skill e) (solve x))
    (gmono : ∀ k k' s s', k ≤ k' → s ≤ s' → g k s ≤ g k' s')
    (carry : ∀ x y, solve x ≤ solve y → skill x ≤ skill y)
    (e : X) (first : solve e ≤ solve (edit e e)) (n : Nat) :
    solve (fixed edit e n) ≤ solve (self edit e n) :=
  self_beats_fixed (fun x y => solve x ≤ solve y) (fun _ => Nat.le_refl _)
    (fun _ _ _ => Nat.le_trans) edit
    (fun e e' x x' he hx => by
      show solve _ ≤ solve _
      rw [result, result]; exact gmono _ _ _ _ (carry _ _ he) hx)
    e first n

/-- The claim just made about the lossy world, checked. -/
theorem lossy_fails_only_carry :
    (∃ g : Nat → Nat → Nat, (∀ e x, (lift lossy e x).val = g (lossy e) x.val) ∧
      (∀ k k' s s', k ≤ k' → s ≤ s' → g k s ≤ g k' s')) ∧
    ¬ ∀ x y : Fin 3, x.val ≤ y.val → lossy x ≤ lossy y := by
  refine ⟨⟨fun k s => if s < k ∧ s < 2 then s + 1 else s, by decide, ?_⟩, by decide⟩
  intro k k' s s' hk hs
  dsimp only; split <;> split <;> omega

/-! ## A4. A linear model with numbers -/

/-- Negative skill is read as no skill. -/
def clip (q : Rat) : Rat := if 0 ≤ q then q else 0

/-- Something with a solving score and an editing skill. -/
structure Agent where
  solve : Rat
  skill : Rat

/-- An editor of skill `k` adds `k` to the object's solving score and `r * k` to its editing
skill.  The transfer rate `r` is any rational; skill cannot go below zero. -/
def work (r : Rat) (ed x : Agent) : Agent := ⟨x.solve + ed.skill, clip (x.skill + r * ed.skill)⟩

/-- Fixed editor: solving grows in a straight line, whatever `r` is. -/
theorem fixed_linear (r : Rat) (a : Agent) (n : Nat) :
    (fixed (work r) a n).solve = a.solve + n * a.skill := by
  induction n with
  | zero => simp [fixed]; grind
  | succ n ih => simp only [fixed, work, ih, Rat.natCast_add]; grind

theorem clip_nonneg (q : Rat) : 0 ≤ clip q := by unfold clip; split <;> grind

/-- One self-edit multiplies skill by `clip (1 + r)`. -/
theorem self_skill_step (r : Rat) (a : Agent) (h : 0 ≤ a.skill) :
    (work r a a).skill = clip (1 + r) * a.skill := by
  have e : a.skill + r * a.skill = (1 + r) * a.skill := by grind
  simp only [work, e, clip]
  by_cases h1 : 0 ≤ 1 + r
  · rw [if_pos h1, if_pos (Rat.mul_nonneg h1 h)]
  · rw [if_neg h1, Rat.zero_mul]
    split
    · have := Rat.mul_le_mul_of_nonneg_right (show 1 + r ≤ 0 by grind) h
      grind
    · rfl

/-- Self-editing: skill is geometric, `(1 + r) ^ n * skill₀` (with `1 + r` clipped at zero). -/
theorem self_skill (r : Rat) (a : Agent) (h : 0 ≤ a.skill) (n : Nat) :
    (self (work r) a n).skill = clip (1 + r) ^ n * a.skill ∧
    0 ≤ (self (work r) a n).skill := by
  induction n with
  | zero => simp [self, h]
  | succ n ih =>
    rw [self, self_skill_step r _ ih.2]
    exact ⟨by rw [ih.1, Rat.pow_succ]; grind, Rat.mul_nonneg (clip_nonneg _) ih.2⟩

/-- Self-editing: solving is the matching geometric sum, written without division. -/
theorem self_solve (r : Rat) (a : Agent) (h : 0 ≤ a.skill) (n : Nat) :
    (clip (1 + r) - 1) * ((self (work r) a n).solve - a.solve) =
      a.skill * (clip (1 + r) ^ n - 1) := by
  induction n with
  | zero => simp [self]; grind
  | succ n ih =>
    simp only [self, work, (self_skill r a h n).1, Rat.pow_succ]; grind

/-- For `r ≤ -1` (an edit wipes out the editor's own skill) self-editing stops dead after one
step. -/
theorem self_stops (r : Rat) (hr : r ≤ -1) (a : Agent) (h : 0 ≤ a.skill) (n : Nat) :
    (self (work r) a (n + 1)).solve = a.solve + a.skill := by
  have g : clip (1 + r) = 0 := by unfold clip; split <;> grind
  have s : ∀ n, (self (work r) a (n + 1)).skill = 0 := fun n => by
    rw [(self_skill r a h _).1, g, Rat.pow_succ]; grind
  induction n with
  | zero => rfl
  | succ n ih => rw [self, work, ih, s]; grind

/-- The verdict.  From the second edit on, self-editing is ahead exactly when `r > 0`, level
exactly when `r = 0`, and behind exactly when `r < 0`.  All that matters is whether an edit that
improves solving also improves editing. -/
theorem verdict (r : Rat) (a : Agent) (h : 0 < a.skill) (n : Nat) (hn : 2 ≤ n) :
    ((fixed (work r) a n).solve < (self (work r) a n).solve ↔ 0 < r) ∧
    ((fixed (work r) a n).solve = (self (work r) a n).solve ↔ r = 0) ∧
    ((self (work r) a n).solve < (fixed (work r) a n).solve ↔ r < 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  -- `k` is the self-editor's skill, `d` its lead; the lead grows by `k n - a.skill` each round
  let k := fun n => (self (work r) a n).skill
  let d := fun n => (self (work r) a n).solve - (fixed (work r) a n).solve
  have h0 : 0 ≤ a.skill := Rat.le_of_lt h
  have hk : ∀ n, k (n + 1) = clip (1 + r) * k n :=
    fun n => self_skill_step r _ (self_skill r a h0 n).2
  have hd : ∀ n, d (n + 1) = d n + (k n - a.skill) := fun n => by
    show (_ + k n) - (_ + a.skill) = (_ - _) + (k n - a.skill); grind
  have k1 : k 1 = clip (1 + r) * a.skill := hk 0
  have d2 : d 2 = k 1 - a.skill := by
    have : d 0 = a.solve - a.solve := rfl
    have : k 0 = a.skill := rfl
    have := hd 0; have := hd 1; grind
  have lead : (0 < r → 0 < d (m + 2)) ∧ (r = 0 → d (m + 2) = 0) ∧ (r < 0 → d (m + 2) < 0) := by
    refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
    · have g : 1 < clip (1 + r) := by unfold clip; split <;> grind
      have : 0 < d (m + 2) ∧ a.skill < k (m + 1) := by
        clear hn
        induction m with
        | zero => have := Rat.mul_lt_mul_of_pos_right g h; grind
        | succ m ih =>
          have := Rat.mul_lt_mul_of_pos_right g (show 0 < k (m + 1) by grind)
          rw [hd, hk (m + 1)]; grind
      exact this.1
    · have g : clip (1 + r) = 1 := by unfold clip; split <;> grind
      have : d (m + 2) = 0 ∧ k (m + 1) = a.skill := by
        clear hn
        induction m with
        | zero => grind
        | succ m ih => rw [hd, hk (m + 1), g]; grind
      exact this.1
    · have g : clip (1 + r) < 1 := by unfold clip; split <;> grind
      have small := Rat.mul_lt_mul_of_pos_right g h
      have : d (m + 2) < 0 ∧ k (m + 1) < a.skill := by
        clear hn
        induction m with
        | zero => grind
        | succ m ih =>
          have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt ih.2) (clip_nonneg (1 + r))
          rw [hd, hk (m + 1)]; grind
      exact this.1
  have hm : d (m + 2) = (self (work r) a (m+2)).solve - (fixed (work r) a (m+2)).solve := rfl
  rw [hm] at lead
  clear hk hd k1 d2 hm
  have tri : r < 0 ∨ r = 0 ∨ 0 < r := by grind
  rcases tri with hr | hr | hr
  · have := lead.2.2 hr; grind
  · have := lead.2.1 hr; grind
  · have := lead.1 hr; grind

/-- Why skill is clipped.  If skill may go NEGATIVE, "loses iff `r < 0`" is false: with
`r = -3` skills run 1, -2, 4, -8, 16 and after five edits self-editing has solving score 11
against 5 for the fixed editor. -/
theorem unclipped_verdict_fails :
    let raw : Int × Int → Int × Int → Int × Int := fun ed x => (x.1 + ed.2, x.2 + (-3) * ed.2)
    (self raw (0, 1) 5).1 = 11 ∧ (fixed raw (0, 1) 5).1 = 5 := by decide

end Editor
