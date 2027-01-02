/-!
# What changes the law is what you may ask

A threshold world is a number `w`; task `t` has right answer "yes" iff `w ≤ t`.
A learner that CHOOSES its questions pins down one of `2 ^ m` worlds with `m` questions.
Question lists fixed in advance must contain the boundary tasks of every world, all but one of
the `2 ^ m` tasks.
-/
namespace Ask

/-- A learner that asks yes/no questions of kind `Q`, each chosen from the answers so far, and
ends with a guess. -/
inductive Asker (Q W : Type _) where
  | guess (w : W)
  | ask (q : Q) (yes no : Asker Q W)

namespace Asker
variable {Q W : Type _}

/-- Questions asked in the worst case. -/
def depth : Asker Q W → Nat
  | guess _ => 0
  | ask _ y n => max y.depth n.depth + 1

/-- The guess reached when `answer` gives the answers. -/
def run (answer : Q → Bool) : Asker Q W → W
  | guess w => w
  | ask q y n => if answer q then y.run answer else n.run answer

end Asker

/-- The right answer to task `t` in threshold world `w`. -/
def label (w t : Nat) : Bool := decide (w ≤ t)

/-- Binary search among the `2 ^ m` worlds from `lo` on. -/
def search (lo : Nat) : Nat → Asker Nat Nat
  | 0 => .guess lo
  | m + 1 => .ask (lo + 2 ^ m - 1) (search lo m) (search (lo + 2 ^ m) m)

/-- **Choosing: `m` questions are enough.** -/
theorem search_works (m lo w : Nat) (h1 : lo ≤ w) (h2 : w < lo + 2 ^ m) :
    (search lo m).run (label w) = w ∧ (search lo m).depth = m := by
  induction m generalizing lo w with
  | zero => exact ⟨by simp only [search, Asker.run]; omega, rfl⟩
  | succ m ih =>
    have p : 0 < 2 ^ m := Nat.pow_pos (by decide)
    have d : ∀ lo, (search lo m).depth = m := fun lo => (ih lo lo (Nat.le_refl _) (by omega)).2
    rw [Nat.pow_succ] at h2
    refine ⟨?_, by simp [search, Asker.depth, d]⟩
    simp only [search, Asker.run, label, decide_eq_true_eq]
    split
    · exact (ih lo w h1 (by omega)).1
    · exact (ih (lo + 2 ^ m) w (by omega) (by omega)).1

/-- **No way of asking does better.**  For worlds and yes/no questions of any kind, an asker
that is right in every world of a list without repeats has `length ≤ 2 ^ depth`. -/
theorem questions_needed {Q W : Type _} (answer : W → Q → Bool) (A : Asker Q W) (l : List W)
    (distinct : l.Nodup) (ok : ∀ w ∈ l, A.run (answer w) = w) : l.length ≤ 2 ^ A.depth := by
  induction A generalizing l with
  | guess v =>
    match l, distinct, ok with
    | [], _, _ => simp
    | [_], _, _ => simp [Asker.depth]
    | a :: b :: l, d, ok =>
      have h1 : v = a := ok a (by simp)
      have h2 : v = b := ok b (by simp)
      simp [← h1, ← h2] at d
  | ask q y n ihy ihn =>
    have hy := ihy (l.filter fun w => answer w q) (distinct.filter _) (fun w hw => by
      have ⟨hl, ha⟩ := List.mem_filter.1 hw
      have := ok w hl
      rwa [Asker.run, if_pos ha] at this)
    have hn := ihn (l.filter fun w => !answer w q) (distinct.filter _) (fun w hw => by
      have ⟨hl, ha⟩ := List.mem_filter.1 hw
      have := ok w hl
      rwa [Asker.run, if_neg (by simpa using ha)] at this)
    have split := (List.filter_append_perm (fun w => answer w q) l).length_eq
    rw [List.length_append] at split
    have py : 2 ^ y.depth ≤ 2 ^ max y.depth n.depth :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have pn : 2 ^ n.depth ≤ 2 ^ max y.depth n.depth :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    simp only [Asker.depth, Nat.pow_succ]; omega

/-- **Exactly `m` questions.**  `m` is the worst-case number of questions needed to identify a
threshold below `2 ^ m`: some asker does it with `m`, and none with fewer. -/
theorem exactly_m_questions (m : Nat) :
    (∃ A : Asker Nat Nat, A.depth = m ∧ ∀ w, w < 2 ^ m → A.run (label w) = w) ∧
    ∀ A : Asker Nat Nat, (∀ w, w < 2 ^ m → A.run (label w) = w) → m ≤ A.depth := by
  have p : 0 < 2 ^ m := Nat.pow_pos (by decide)
  refine ⟨⟨search 0 m, (search_works m 0 0 (Nat.le_refl _) (by omega)).2,
    fun w h => (search_works m 0 w (Nat.zero_le _) (by omega)).1⟩, ?_⟩
  · intro A ok
    have := questions_needed label A (List.range (2 ^ m)) List.nodup_range
      (fun w h => ok w (List.mem_range.1 h))
    rw [List.length_range] at this
    exact (Nat.pow_le_pow_iff_right (by decide)).1 this

/-- The observed tasks `S` settle which of the worlds `0, ..., K - 1` is the true one, `w`: every
world that agrees with `w` on `S` is `w`. -/
def Settles (K : Nat) (S : Nat → Prop) (w : Nat) : Prop :=
  ∀ v, v < K → (∀ t, S t → label v t = label w t) → v = w

/-- **Being shown.**  Observed tasks settle the world exactly when they include its two boundary
neighbours: the last "no" task `w - 1` (if there is one) and the first "yes" task `w` (unless `w`
is the last world).  Nothing else helps, and nothing can replace them. -/
theorem settles_iff_boundary (K : Nat) (S : Nat → Prop) (w : Nat) (hw : w < K) :
    Settles K S w ↔ (0 < w → S (w - 1)) ∧ (w + 1 < K → S w) := by
  simp only [Settles, label, decide_eq_decide]
  constructor
  · intro h
    refine ⟨fun h0 => Classical.byContradiction fun no => ?_,
            fun h1 => Classical.byContradiction fun no => ?_⟩
    · have := h (w - 1) (by omega) (fun t ht => by
        have : t ≠ w - 1 := fun e => no (e ▸ ht)
        omega)
      omega
    · have := h (w + 1) h1 (fun t ht => by
        have : t ≠ w := fun e => no (e ▸ ht)
        omega)
      omega
  · intro ⟨a, b⟩ v hv h
    by_cases h1 : v < w
    · have := h _ (a (by omega)); omega
    · by_cases h2 : w < v
      · have := h _ (b (by omega)); omega
      · omega

/-- **The price of not choosing.**  A set of tasks picked in advance settles every world below
`K` iff it contains every task below `K - 1`.  For `K = 2 ^ m` that is `2 ^ m - 1` tasks, against
`m` chosen questions. -/
theorem fixed_list_needs_every_task (K : Nat) (S : Nat → Prop) :
    (∀ w, w < K → Settles K S w) ↔ ∀ t, t + 1 < K → S t := by
  constructor
  · intro h t ht
    exact ((settles_iff_boundary K S t (by omega)).1 (h t (by omega))).2 ht
  · intro h w hw
    exact (settles_iff_boundary K S w hw).2 ⟨fun h0 => h _ (by omega), fun h1 => h _ h1⟩

end Ask
