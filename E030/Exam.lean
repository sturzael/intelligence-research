/-!
# A fixed exam can only certify so many improvements

An exam has `q` yes/no items.  New versions come from an ARBITRARY producer, which sees the whole
history of versions tried so far (accepted or not) and may even know the exam.  A new version is
accepted only if it scores at least `m` more than the current one.
-/
namespace Exam
variable {V : Type _} {q : Nat}

/-- Number of items version `v` gets right; `right v i` says whether it gets item `i` right. -/
def score (right : V → Fin q → Bool) (v : V) : Nat := (List.finRange q).countP (right v)

theorem score_le (right : V → Fin q → Bool) (v : V) : score right v ≤ q := by
  have := List.countP_le_length (p := right v) (l := List.finRange q)
  rwa [List.length_finRange] at this

/-- The state of the process. -/
structure State (V : Type _) where
  current : V
  history : List V
  accepted : Nat

/-- One round: the producer proposes a version, the exam accepts it or not. -/
def round (right : V → Fin q → Bool) (m : Nat) (produce : List V → V) (s : State V) : State V :=
  let v := produce s.history
  if score right s.current + m ≤ score right v then ⟨v, v :: s.history, s.accepted + 1⟩
  else ⟨s.current, v :: s.history, s.accepted⟩

/-- `n` rounds from version `v₀`. -/
def run (right : V → Fin q → Bool) (m : Nat) (produce : List V → V) (v₀ : V) : Nat → State V
  | 0 => ⟨v₀, [v₀], 0⟩
  | n + 1 => round right m produce (run right m produce v₀ n)

/-- Every accepted change is paid for with `m` points of score. -/
theorem accepted_paid (right : V → Fin q → Bool) (m : Nat) (produce : List V → V) (v₀ : V)
    (n : Nat) : score right v₀ + (run right m produce v₀ n).accepted * m
      ≤ score right (run right m produce v₀ n).current := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    simp only [run, round]
    split
    · simp only [Nat.add_mul, Nat.one_mul]; omega
    · exact ih

/-- **Exam wall, with margin.**  However long it runs and whatever makes the versions, at most
`(q - starting score) / m` changes are ever accepted; in particular at most `q / m`. -/
theorem exam_wall (right : V → Fin q → Bool) (m : Nat) (hm : 0 < m) (produce : List V → V)
    (v₀ : V) (n : Nat) :
    (run right m produce v₀ n).accepted ≤ (q - score right v₀) / m ∧
    (run right m produce v₀ n).accepted ≤ q / m := by
  have h1 := accepted_paid right m produce v₀ n
  have h2 := score_le right (run right m produce v₀ n).current
  exact ⟨(Nat.le_div_iff_mul_le hm).2 (by omega), (Nat.le_div_iff_mul_le hm).2 (by omega)⟩

/-- **Exam wall.**  "Strictly better" is margin one: at most `q` accepted changes, ever. -/
theorem exam_wall_strict (right : V → Fin q → Bool) (produce : List V → V) (v₀ : V) (n : Nat) :
    (run right 1 produce v₀ n).accepted ≤ q := by
  have := (exam_wall right 1 Nat.one_pos produce v₀ n).2
  rwa [Nat.div_one] at this

/-- The wall is reached: with 6 items, the producer whose version `k` knows the first `k` items
gets 6 changes accepted and then no more; with margin 4, version `k` knowing the first `4 * k`,
it gets `6 / 4 = 1`. -/
theorem wall_is_reached :
    let knows : Nat → Fin 6 → Bool := fun k i => decide (i.val < k)
    (run knows 1 List.length 0 6).accepted = 6 ∧ (run knows 1 List.length 0 8).accepted = 6 ∧
    (run knows 4 (fun h => 4 * h.length) 0 8).accepted = 1 := by decide

end Exam
