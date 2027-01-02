import Char
/-! How many machines are needed to pass a level. Lean 4.24.0, no Mathlib. -/
namespace Wide
variable {d n : Nat}

/-- The smallest number of machines that reaches level `l`. -/
def need (d n : Nat) : Nat → Nat | 0 => 0 | k + 1 => k * n / d + 1

theorem need_le (hn : 0 < n) (hd : 0 < d) {l c : Nat} : l ≤ slot d n c ↔ need d n l ≤ c := by
  cases l with
  | zero => simp [need]
  | succ k =>
    rw [Nat.succ_le, lt_slot hn, need, Nat.succ_le, Nat.div_lt_iff_lt_mul hd, Nat.mul_comm c d]
theorem slot_need (hn : 0 < n) (hd : 0 < d) (l : Nat) : l ≤ slot d n (need d n l) := (need_le hn hd).2 (Nat.le_refl _)
theorem need_mono {a b : Nat} (h : a ≤ b) : need d n a ≤ need d n b := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a => cases b with
    | zero => omega
    | succ b => exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul_right n (by omega)))
theorem need_pos {l : Nat} (h : 1 ≤ l) : 1 ≤ need d n l := by cases l with | zero => omega | succ k => exact Nat.succ_le_succ (Nat.zero_le _)

/-- The numbers of machines with which every fault shows: more than `d`, and if the lowest level `M` of a `smor` line is too low to make a share of level `k` safe,
then the machines outside that share can win a tie. -/
structure Fit (d n M : Nat) : Prop where
  two : 2 ≤ n - 1
  pos : 1 ≤ d
  more : d + 1 ≤ n
  half : ∀ k, 1 ≤ k → k ≤ d → M + 2 * k ≤ 2 * d + 2 → need d n M + 2 * need d n k ≤ 2 * n

theorem need_next (h : d ≤ n) (hd : 0 < d) (l : Nat) : need d n l < need d n (l + 1) := by
  cases l with
  | zero => exact Nat.succ_pos _
  | succ k =>
    refine Nat.succ_lt_succ (Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hd).2 ?_))
    have := Nat.div_mul_le_self (k * n) d
    rw [Nat.succ_mul, Nat.add_mul]; omega
theorem need_lt (h : d ≤ n) (hd : 0 < d) {a b : Nat} (l : a < b) : need d n a < need d n b := Nat.lt_of_lt_of_le (need_next h hd a) (need_mono l)
theorem slot_need_eq (h : d ≤ n) (hd : 0 < d) (l : Nat) : slot d n (need d n l) = l := by
  have hn : 0 < n := by omega
  refine Nat.le_antisymm (Nat.le_of_not_lt fun c => ?_) (slot_need hn hd l)
  have := (need_le hn hd (l := l + 1)).1 c; have := need_next h hd l; omega
/-- All but one machine reach the top level. -/
theorem need_top (h : d + 1 ≤ n) (hd : 0 < d) : need d n d + 1 ≤ n := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [need, Nat.add_assoc]
  refine Nat.add_le_of_le_sub (by omega) (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).2 ?_))
  have e : (n - (1 + 1)).succ = n - 1 := by omega
  rw [e, Nat.mul_comm (n - 1), Nat.mul_sub, Nat.succ_mul, Nat.mul_one]; 
  have := Nat.mul_le_mul_left k (show 1 ≤ n by omega)
  omega
theorem need_two (h : d + 1 ≤ n) {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (s : a + b ≤ d + 1) : need d n a + need d n b ≤ n := by
  obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  simp only [need]
  have p := Nat.div_mul_le_self (a * n) d; have q := Nat.div_mul_le_self (b * n) d
  have r : (a + b + 1) * n ≤ d * n := Nat.mul_le_mul_right n (by omega)
  rw [Nat.add_mul, Nat.add_mul] at r
  have : (a * n / d + b * n / d + 1) * d < n * d := by rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm n d]; omega
  have := Nat.lt_of_mul_lt_mul_right this; omega

theorem need_small {l : Nat} (h : l ≤ d) : need d (d + 1) l = l := by
  cases l with
  | zero => rfl
  | succ k =>
    have hd : 0 < d := by omega
    rw [need, Nat.mul_succ, Nat.mul_comm k d, Nat.add_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega)] 
    omega
/-- `d + 1` machines are such a number. -/
theorem fit_small {M : Nat} (hd : 2 ≤ d) (hM : M ≤ d) : Fit d (d + 1) M where
  two := by omega
  pos := by omega
  more := Nat.le_refl _
  half := fun k _ b e => by rw [need_small b, need_small hM]; omega
/-- So is every number from `2d + 1` on, and `2d` if `M` is odd (that is, if half of the share of the `smor` line is a multiple of 1/d). -/
theorem fit_large {M : Nat} (hd : 1 ≤ d) (n3 : 3 ≤ n) (h : 2 * d + 1 ≤ n ∨ 2 * d ≤ n ∧ M % 2 = 1) : Fit d n M where
  two := by omega
  pos := hd
  more := by omega
  half := fun k a b e => by
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    cases M with
    | zero => have := need_top (d := d) (n := n) (by omega) hd; have := need_mono (d := d) (n := n) b; simp only [need] at *; omega
    | succ m =>
      simp only [need]
      have q1 := Nat.div_mul_le_self (k * n) d
      have top := need_top (d := d) (n := n) (by omega) hd; have le : k * n / d + 1 ≤ need d n d := need_mono (a := k + 1) b
      have lt : m * n / d < 2 * (n - (k * n / d + 1)) := by
        rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_assoc, Nat.sub_mul, Nat.add_mul, Nat.mul_comm n d]
        rcases h with h | ⟨h, od⟩
        · have t : (m + 2 * k + 1) * n ≤ (2 * d) * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at t; omega
        · have t : (m + 2 * k + 2) * n ≤ (2 * d) * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at t; omega
      omega
end Wide
