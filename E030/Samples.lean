/-!
# On tasks it has not seen, every learner is a coin flip (averaged over worlds)

`N` equally likely yes/no tasks; a world `f : Fin N → Bool` is the right answer to each.  A
learner sees `T` tasks drawn with repetition, `x : Fin T → Fin N`, with their right answers, and
then answers every task.  The learner is ANY function, so it may be the end product of any
amount of self-improvement: every round of such a loop is again a function of this type.  (It may
not depend on the world `f` except through the answers it saw.)  All statements are exact counts.
-/
namespace Samples

/-! ## Finite sums over all functions -/

/-- Add up `F a` for `a` in the list `l`. -/
def sum {α : Type _} (l : List α) (F : α → Nat) : Nat := (l.map F).sum

/-- Put `a` in front of a function on `Fin n`. -/
def cons {α : Type _} {n : Nat} (a : α) (g : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => a
  | ⟨i + 1, h⟩ => g ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- All functions from `Fin n` to the items of `l`. -/
def allFuns {α : Type _} (l : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => i.elim0]
  | n + 1 => l.flatMap fun a => (allFuns l n).map (cons a)

section sums
variable {α β : Type _}

theorem sum_nil (F : α → Nat) : sum [] F = 0 := rfl
theorem sum_cons (a : α) (l : List α) (F : α → Nat) : sum (a :: l) F = F a + sum l F := by
  simp [sum]

theorem sum_append (l l' : List α) (F : α → Nat) : sum (l ++ l') F = sum l F + sum l' F := by
  induction l with
  | nil => simp [sum_nil]
  | cons a l ih => simp only [List.cons_append, sum_cons, ih, Nat.add_assoc]

theorem sum_map (l : List α) (h : α → β) (F : β → Nat) :
    sum (l.map h) F = sum l fun a => F (h a) := by
  simp [sum, Function.comp_def]

theorem sum_congr {l : List α} {F G : α → Nat} (h : ∀ a, F a = G a) : sum l F = sum l G := by
  rw [funext h]

theorem sum_add (l : List α) (F G : α → Nat) :
    sum l (fun a => F a + G a) = sum l F + sum l G := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sum_cons, ih]; omega

theorem sum_const (l : List α) (c : Nat) : sum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sum_nil]
  | cons a l ih => rw [sum_cons, ih, List.length_cons, Nat.add_mul]; omega

theorem sum_mul (l : List α) (c : Nat) (F : α → Nat) :
    sum l (fun a => c * F a) = c * sum l F := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum_cons, sum_cons, ih, Nat.mul_add]

theorem sum_comm (l : List α) (l' : List β) (F : α → β → Nat) :
    (sum l fun a => sum l' fun b => F a b) = sum l' fun b => sum l fun a => F a b := by
  induction l with
  | nil => simp [sum_nil, sum_const]
  | cons a l ih => simp only [sum_cons, ih, sum_add]

/-- If no item reaches the average, the total cannot either. -/
theorem exists_ge_average (l : List α) (F : α → Nat) (c : Nat) (ne : l ≠ [])
    (h : l.length * c ≤ sum l F) : ∃ a ∈ l, c ≤ F a := by
  induction l with
  | nil => exact absurd rfl ne
  | cons a l ih =>
    rw [sum_cons, List.length_cons, Nat.add_mul] at h
    by_cases ha : c ≤ F a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · cases l with
      | nil => simp [sum_nil] at h; exact absurd h ha
      | cons b l =>
        obtain ⟨x, hx, hc⟩ := ih (by simp) (by omega)
        exact ⟨x, List.mem_cons_of_mem _ hx, hc⟩

theorem sum_allFuns_succ (l : List α) (n : Nat) (F : (Fin (n + 1) → α) → Nat) :
    sum (allFuns l (n + 1)) F = sum l fun a => sum (allFuns l n) fun g => F (cons a g) := by
  have : ∀ k : List α, sum (k.flatMap fun a => (allFuns l n).map (cons a)) F =
      sum k fun a => sum (allFuns l n) fun g => F (cons a g) := by
    intro k
    induction k with
    | nil => rfl
    | cons a k ih => rw [List.flatMap_cons, sum_append, ih, sum_map, sum_cons]
  exact this l

/-- `allFuns` has the right number of entries ... -/
theorem length_allFuns (l : List α) (n : Nat) : (allFuns l n).length = l.length ^ n := by
  have one : ∀ {γ : Type _} (k : List γ), k.length = sum k fun _ => 1 := by simp [sum_const]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [one, sum_allFuns_succ]
    simp only [sum_const, ih, Nat.mul_one, Nat.pow_succ, Nat.mul_comm]

/-- ... and misses nothing, so (over all of `α`) it lists every function exactly once. -/
theorem mem_allFuns (l : List α) (full : ∀ a, a ∈ l) (n : Nat) (f : Fin n → α) :
    f ∈ allFuns l n := by
  induction n with
  | zero => simp only [allFuns, List.mem_singleton]; funext i; exact i.elim0
  | succ n ih =>
    refine List.mem_flatMap.2 ⟨f 0, full _, List.mem_map.2 ⟨fun i => f i.succ, ih _, ?_⟩⟩
    funext ⟨i, hi⟩; cases i <;> rfl

end sums

/-! ## Worlds, samples, learners -/

/-- All `2 ^ N` worlds. -/
def worlds (N : Nat) : List (Fin N → Bool) := allFuns [false, true] N
/-- All `N ^ T` samples of `T` tasks. -/
def samples (N T : Nat) : List (Fin T → Fin N) := allFuns (List.finRange N) T

/-- From the tasks seen and their right answers to an answer for every task. -/
abbrev Learner (N T : Nat) := (Fin T → Fin N) → (Fin T → Bool) → Fin N → Bool

/-- `1` if task `t` is not in the sample, else `0`. -/
def unseen {N T : Nat} (x : Fin T → Fin N) (t : Fin N) : Nat := if ∀ i, x i ≠ t then 1 else 0

/-- `1` if in world `f` the learner, trained on `x`, answers `t` wrongly, else `0`. -/
def wrong {N T : Nat} (L : Learner N T) (f : Fin N → Bool) (x : Fin T → Fin N) (t : Fin N) :
    Nat := if L x (fun i => f (x i)) t ≠ f t then 1 else 0

/-- The world that differs from `f` at `t` only. -/
def flip {N : Nat} (t : Fin N) (f : Fin N → Bool) : Fin N → Bool :=
  fun u => if u = t then !f u else f u

/-- **Two-world version.**  If `t` was not in the sample, the learner is wrong on `t` in exactly
one of the two worlds that differ only at `t`: it saw the same thing in both. -/
theorem wrong_in_one_of_two {N T : Nat} (L : Learner N T) (f : Fin N → Bool)
    (x : Fin T → Fin N) (t : Fin N) (h : ∀ i, x i ≠ t) :
    wrong L f x t + wrong L (flip t f) x t = 1 := by
  have same : (fun i => flip t f (x i)) = fun i => f (x i) := by
    funext i; simp [flip, h i]
  simp only [wrong, same]
  have : flip t f t = !f t := by simp [flip]
  rw [this]
  cases L x (fun i => f (x i)) t <;> cases f t <;> decide

/-- Flipping one answer only permutes the worlds. -/
theorem sum_flip {N : Nat} (t : Fin N) (F : (Fin N → Bool) → Nat) :
    (sum (worlds N) fun f => F (flip t f)) = sum (worlds N) F := by
  induction N with
  | zero => exact t.elim0
  | succ N ih =>
    obtain ⟨t, ht⟩ := t
    simp only [worlds, sum_allFuns_succ, sum_cons, sum_nil] at *
    cases t with
    | zero =>
      have h : ∀ a (g : Fin N → Bool), flip ⟨0, ht⟩ (cons a g) = cons (!a) g := by
        intro a g; funext ⟨i, hi⟩; cases i <;> simp [flip, cons]
      simp only [h, Bool.not_false, Bool.not_true]; omega
    | succ t =>
      have h : ∀ a (g : Fin N → Bool), flip ⟨t + 1, ht⟩ (cons a g) =
          cons a (flip ⟨t, Nat.lt_of_succ_lt_succ ht⟩ g) := by
        intro a g; funext ⟨i, hi⟩; cases i <;> simp [flip, cons]
      simp only [h, ih _ fun g => F (cons false g), ih _ fun g => F (cons true g)]

/-- **Coin-flip law.**  Among all (world, sample, unseen task) triples, every learner answers
exactly half wrongly. -/
theorem unseen_wrong_exactly_half {N T : Nat} (L : Learner N T) :
    2 * (sum (worlds N) fun f => sum (samples N T) fun x => sum (List.finRange N) fun t =>
      unseen x t * wrong L f x t) =
    sum (worlds N) fun _ => sum (samples N T) fun x => sum (List.finRange N) fun t =>
      unseen x t := by
  have swap : ∀ G : (Fin N → Bool) → (Fin T → Fin N) → Fin N → Nat,
      (sum (worlds N) fun f => sum (samples N T) fun x => sum (List.finRange N) (G f x)) =
      sum (samples N T) fun x => sum (List.finRange N) fun t => sum (worlds N) fun f =>
        G f x t := by
    intro G; rw [sum_comm]; exact sum_congr fun x => sum_comm _ _ _
  rw [swap, swap, ← sum_mul]
  refine sum_congr fun x => ?_
  rw [← sum_mul]
  refine sum_congr fun t => ?_
  rw [Nat.two_mul]
  conv => lhs; arg 2; rw [← sum_flip t]
  rw [← sum_add]
  refine sum_congr fun f => ?_
  rw [← Nat.mul_add]
  by_cases h : ∀ i, x i ≠ t
  · rw [wrong_in_one_of_two L f x t h, Nat.mul_one]
  · simp [unseen, h]

/-- Exactly one task equals `t`. -/
theorem count_ne (N : Nat) (t : Fin N) :
    (sum (List.finRange N) fun a => if a ≠ t then 1 else 0) = N - 1 := by
  induction N with
  | zero => exact t.elim0
  | succ N ih =>
    rw [List.finRange_succ, sum_cons, sum_map]
    obtain ⟨t, ht⟩ := t
    cases t with
    | zero => simp [Fin.ext_iff, sum_const]
    | succ t =>
      have := ih ⟨t, Nat.lt_of_succ_lt_succ ht⟩
      simp only [Fin.ext_iff, Fin.val_succ, ne_eq, Nat.add_right_cancel_iff] at *
      rw [this]; simp; omega

/-- Exactly `(N - 1) ^ T` of the `N ^ T` samples miss a given task. -/
theorem samples_missing (N T : Nat) (t : Fin N) :
    (sum (samples N T) fun x => unseen x t) = (N - 1) ^ T := by
  induction T with
  | zero =>
    have : unseen (fun i : Fin 0 => i.elim0) t = 1 := if_pos fun i => i.elim0
    simp [samples, allFuns, sum, this]
  | succ T ih =>
    have h : ∀ a (g : Fin T → Fin N),
        unseen (cons a g) t = (if a ≠ t then 1 else 0) * unseen g t := by
      intro a g
      have : (∀ i, cons a g i ≠ t) ↔ a ≠ t ∧ ∀ i, g i ≠ t :=
        ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun h => fun ⟨i, hi⟩ => by
          cases i with
          | zero => exact h.1
          | succ i => exact h.2 _⟩
      simp only [unseen, this]
      by_cases h1 : a ≠ t <;> by_cases h2 : ∀ i, g i ≠ t <;> simp [h1, h2]
    simp only [samples, sum_allFuns_succ, h, sum_mul] at *
    rw [ih]
    simp only [Nat.mul_comm _ ((N - 1) ^ T), sum_mul, count_ne, Nat.pow_succ]

/-- **Error wall.**  For every learner some world defeats it: summed over all `N ^ T` equally
likely samples, twice its errors on unseen tasks number at least `N * (N - 1) ^ T`.  Dividing by
`2 * N ^ T`, its expected number of errors is at least `(1/2) * N * (1 - 1/N) ^ T`. -/
theorem some_world_defeats {N T : Nat} (L : Learner N T) :
    ∃ f : Fin N → Bool, N * (N - 1) ^ T ≤
      2 * sum (samples N T) fun x => sum (List.finRange N) fun t => unseen x t * wrong L f x t := by
  have total := unseen_wrong_exactly_half L
  have inner : (sum (samples N T) fun x => sum (List.finRange N) fun t => unseen x t) =
      N * (N - 1) ^ T := by
    rw [sum_comm, sum_congr (samples_missing N T), sum_const, List.length_finRange]
  rw [inner, sum_const, ← sum_mul] at total
  have ne : worlds N ≠ [] := fun h => by
    have := length_allFuns [false, true] N
    rw [show allFuns [false, true] N = [] from h] at this
    exact absurd this (Nat.ne_of_lt (Nat.pow_pos (by decide)))
  obtain ⟨f, _, hf⟩ := exists_ge_average _ _ _ ne (Nat.le_of_eq total.symm)
  exact ⟨f, hf⟩

end Samples
