/-
# With luck, "ahead so far" is never enough by itself

Lean 4.24.0, no Mathlib. Stands on its own, in the style of Watch.lean.

Without luck, if A never slips and B has two memories, watching 2 generations settles whether A ever falls behind (Watch.lean, RESULT 3).
With luck, A can be ahead on the exact average up to any generation you like and still fall behind for ever after: RESULT 1.
Know the top score and how rare a lucky draw can be as well, and there is an exact watching time again: RESULT 2.

The loop that misleads is a late bloomer, the two-state example in Figure 1 of Kearns and Singh, "Near-Optimal Reinforcement Learning in
Polynomial Time" (2002). We assume that every generation makes a fresh draw and that all draws are equally likely.
-/
namespace Luck

/-! ## 1. Loops with luck -/

/-- A loop with luck. Each generation it makes a fresh draw from `k` equally likely numbers, and what it remembers next may depend on it. -/
structure LuckyLoop (S : Type) (k : Nat) where
  start : S
  step : S → Fin k → S
  score : S → Int

/-- What the loop remembers at the end of a run. A run is the list of its draws, latest first. -/
def LuckyLoop.after {S : Type} {k : Nat} (A : LuckyLoop S k) : List (Fin k) → S
  | [] => A.start
  | draw :: run => A.step (A.after run) draw

/-- On every run, whatever is drawn next, the score does not drop. -/
def NeverSlips {S : Type} {k : Nat} (A : LuckyLoop S k) : Prop := ∀ run draw, A.score (A.after run) ≤ A.score (A.after (draw :: run))

/-- All the runs of `n` draws: take every run that is one draw shorter and add each possible draw. -/
def runs (k : Nat) : Nat → List (List (Fin k))
  | 0 => [[]]
  | n + 1 => (List.finRange k).flatMap fun draw => (runs k n).map (draw :: ·)

/-- A check on that list. It holds every run of `n` draws and nothing else, no run twice, k^n in all. -/
theorem every_run_once (k n : Nat) : (∀ run, run ∈ runs k n ↔ run.length = n) ∧ (runs k n).Nodup ∧ (runs k n).length = k ^ n := by
  have draws : (List.finRange k).Nodup := List.pairwise_iff_getElem.2 (by simp; omega)
  induction n with
  | zero => simp [runs]
  | succ n ih =>
    refine ⟨fun run => by cases run <;> simp [runs, ih, List.finRange], ?_, by simp [runs, ih, List.map_const', Nat.pow_succ']⟩
    simp only [List.Nodup, runs, List.pairwise_flatMap, List.pairwise_map] at *
    exact ⟨fun _ _ => by simpa using ih.2.1, draws.imp (by simp +contextual)⟩

/-- The expected score after `n` generations, times k^n: the final scores of all k^n runs, added up. The runs are equally likely, so
dividing by k^n would give the expected score itself. We never need to, because two loops are only compared at the same k and n. -/
def LuckyLoop.total {S : Type} {k : Nat} (A : LuckyLoop S k) (n : Nat) : Int := ((runs k n).map fun run => A.score (A.after run)).sum

/-! ## 2. The late bloomer -/

/-- If the score is `u` on the runs with property `p` and `v` on the others, this is what the scores add up to. -/
theorem two_values {α : Type} (p : α → Bool) (u v : Int) : ∀ l : List α, (l.map fun x => if p x then u else v).sum = v * l.length - (v - u) * (l.filter p).length
  | [] => by simp
  | x :: l => by
    have ih := two_values p u v l
    cases h : p x <;> simp [h, ih] <;> grind

theorem not_start {s t : Bool} (h : ¬ s = t) : s = !t := by cases s <;> cases t <;> simp_all

/-- How many draws leave the loop where it started. -/
def idle {k : Nat} (C : LuckyLoop Bool k) : Nat := ((List.finRange k).filter fun d => C.step C.start d == C.start).length

/-- If the second memory is never left, the loop is still on its first memory in idle^n of the runs. -/
theorem still_waiting {k : Nat} (C : LuckyLoop Bool k) (stay : ∀ d, C.step (!C.start) d = !C.start) (n : Nat) :
    ((runs k n).filter fun run => C.after run == C.start).length = idle C ^ n := by
  induction n with
  | zero => simp [runs, LuckyLoop.after]
  | succ n ih =>
    have one : ∀ d, (((runs k n).map (d :: ·)).filter fun run => C.after run == C.start).length = if C.step C.start d == C.start then idle C ^ n else 0 := by
      intro d
      rw [List.filter_map, List.length_map, ← ih]
      by_cases hd : C.step C.start d = C.start
      · rw [if_pos (by simpa using hd)]
        congr 1
        refine List.filter_congr fun run _ => ?_
        show (C.step (C.after run) d == C.start) = _
        by_cases hr : C.after run = C.start
        · simp [hr, hd]
        · rw [not_start hr, stay]
      · rw [if_neg (by simpa using hd)]
        simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro run _ e
        have e : C.step (C.after run) d = C.start := by simpa using e
        by_cases hr : C.after run = C.start
        · exact hd (hr ▸ e)
        · rw [not_start hr, stay] at e; revert e; cases C.start <;> simp
    have all : ∀ ds : List (Fin k), ((ds.flatMap fun d => (runs k n).map (d :: ·)).filter fun run => C.after run == C.start).length =
        (ds.filter fun d => C.step C.start d == C.start).length * idle C ^ n := by
      intro ds
      induction ds with
      | nil => simp
      | cons d ds ihd =>
        rw [List.flatMap_cons, List.filter_append, List.length_append, ihd, one]
        cases h : C.step C.start d == C.start <;> simp [h, Nat.add_mul] <;> omega
    rw [runs, all, Nat.pow_succ, Nat.mul_comm]; rfl

/-- A loop that always scores `c` has an expected score of `c`. -/
theorem constant {k : Nat} (C : LuckyLoop Bool k) (c : Int) (h : ∀ run, C.score (C.after run) = c) (n : Nat) : C.total n = c * (k ^ n : Nat) := by
  have := two_values (fun _ => true) c c (runs k n)
  simp only [LuckyLoop.total, h]
  rw [(every_run_once k n).2.2] at this
  simpa using this

/-- Scores 0 until a 1-in-k chance comes up, and `b` from then on. Here k = K + 1. -/
def lateBloomer (K : Nat) (b : Int) : LuckyLoop Bool (K + 1) := ⟨false, fun started draw => draw == 0 || started, fun started => if started then b else 0⟩
/-- Scores `b` for ever. -/
def steady (K : Nat) (b : Int) : LuckyLoop Bool (K + 1) := ⟨true, fun s _ => s, fun _ => b⟩

theorem late_waiting (K : Nat) (b : Int) (n : Nat) : ((runs (K + 1) n).filter fun run => !(lateBloomer K b).after run).length = K ^ n := by
  have := still_waiting (lateBloomer K b) (fun d => by show (d == 0 || true) = true; simp) n
  have idle : idle (lateBloomer K b) = K := by
    have succ : ∀ i : Fin K, (i.succ == (0 : Fin (K + 1))) = false := fun i => by simpa using Fin.succ_ne_zero i
    show ((List.finRange (K + 1)).filter fun d => (d == 0 || false) == false).length = K
    rw [List.finRange_succ]
    simp [List.filter_map, Function.comp_def, succ]
    rw [List.filter_eq_self.2 (fun _ _ => rfl), List.length_finRange]
  rw [idle] at this
  rw [← this]
  congr 1
  refine List.filter_congr fun run _ => ?_
  show _ = ((lateBloomer K b).after run == false)
  cases (lateBloomer K b).after run <;> rfl

theorem late_total (K : Nat) (b : Int) (n : Nat) : (lateBloomer K b).total n = b * ((K + 1) ^ n : Nat) - b * (K ^ n : Nat) := by
  have := two_values (fun run => !(lateBloomer K b).after run) 0 b (runs (K + 1) n)
  rw [late_waiting, (every_run_once (K + 1) n).2.2] at this
  rw [show b * ((K + 1) ^ n : Nat) - b * (K ^ n : Nat) = b * ((K + 1) ^ n : Nat) - (b - 0) * (K ^ n : Nat) by rw [Int.sub_zero], ← this, LuckyLoop.total]
  congr 1
  refine List.map_congr_left fun run _ => ?_
  show (if (lateBloomer K b).after run then b else 0) = _
  cases (lateBloomer K b).after run <;> rfl

theorem steady_total (K : Nat) (b : Int) (n : Nat) : (steady K b).total n = b * ((K + 1) ^ n : Nat) := constant _ _ (fun _ => rfl) n

theorem late_never_slips (K : Nat) {b : Int} (hb : 0 ≤ b) : NeverSlips (lateBloomer K b) := fun run draw => by
  show (if (lateBloomer K b).after run then b else 0) ≤ if draw == 0 || (lateBloomer K b).after run then b else 0
  cases (lateBloomer K b).after run <;> cases draw == 0 <;> simp <;> omega

/-- For the first half of k generations or so, most runs are still waiting. -/
theorem slow {K : Nat} : ∀ n, n ≤ K → (K + 1) ^ n * (K - n) ≤ K ^ n * K
  | 0, _ => by simp
  | n + 1, hn => by
    obtain ⟨j, hj⟩ : ∃ j, K - n = j + 1 := ⟨K - n - 1, by omega⟩
    have step : (K + 1) * (K - (n + 1)) ≤ (K - n) * K := by
      rw [show K - (n + 1) = j by omega, hj, Nat.add_mul, Nat.add_mul, Nat.mul_comm K j]; omega
    have := Nat.mul_le_mul (Nat.le_refl ((K + 1) ^ n)) step; have := Nat.mul_le_mul_right K (slow (K := K) n (by omega))
    grind

/-- By generation k or so, most runs have started. -/
theorem fast {K : Nat} : ∀ n, K ^ n * (K + n) ≤ K * (K + 1) ^ n
  | 0 => by simp
  | n + 1 => by
    have step : K * (K + (n + 1)) ≤ (K + n) * (K + 1) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_comm n K]; omega
    have := Nat.mul_le_mul (Nat.le_refl (K ^ n)) step; have := Nat.mul_le_mul_right (K + 1) (fast (K := K) n)
    grind

/-- RESULT 1. Pick any generation h. There are two loops with two memories each whose scores never drop on any run. A always scores 1. B scores 0
until a lucky draw with a 1-in-k chance, k = 2h + 2, and 2 from then on. Up to generation h, A's expected score is higher. From generation k on, B's is, for ever.
The same goes for "ahead in most runs": B is still waiting in K^n of the (K + 1)^n runs (`late_waiting`), and A's average leads exactly while those are more than half. -/
theorem rare_luck_defeats_watching (h : Nat) : ∃ A B : LuckyLoop Bool (2 * h + 2), NeverSlips A ∧ NeverSlips B ∧
    (∀ n, n ≤ h → B.total n < A.total n) ∧ ∀ n, 2 * h + 2 ≤ n → A.total n < B.total n := by
  refine ⟨steady (2 * h + 1) 1, lateBloomer (2 * h + 1) 2, fun _ _ => Int.le_refl _, late_never_slips _ (by decide), fun n hn => ?_, fun n hn => ?_⟩
  · have most : (2 * h + 2) ^ n < 2 * (2 * h + 1) ^ n := by
      refine Nat.lt_of_mul_lt_mul_right (a := 2 * h + 1) ?_
      have := slow (K := 2 * h + 1) n (by omega)
      have := Nat.mul_lt_mul_of_pos_left (show 2 * h + 1 < 2 * (2 * h + 1 - n) by omega) (Nat.pow_pos (n := n) (show 0 < 2 * h + 2 by omega))
      grind
    rw [late_total, steady_total, show 2 * h + 1 + 1 = 2 * h + 2 from rfl]; omega
  · have most : 2 * (2 * h + 1) ^ n < (2 * h + 2) ^ n := by
      refine Nat.lt_of_mul_lt_mul_left (a := 2 * h + 1) ?_
      have := fast (K := 2 * h + 1) n
      have := Nat.mul_lt_mul_of_pos_left (show 2 * (2 * h + 1) < 2 * h + 1 + n by omega) (Nat.pow_pos (n := n) (show 0 < 2 * h + 1 by omega))
      grind
    rw [late_total, steady_total, show 2 * h + 1 + 1 = 2 * h + 2 from rfl]; omega

/-! ## 3. With a known top score and known odds, watching works again -/

/-- Every two-memory loop that never slips has total c * k^n - d * x^n: it waits on its first score with chance x/k, then jumps up by d for good. -/
theorem shape {K : Nat} (C : LuckyLoop Bool (K + 1)) (never : NeverSlips C) :
    ∃ (c d : Int) (x : Nat), x ≤ K ∧ 0 ≤ d ∧ (∃ s, c = C.score s) ∧ (∃ s, c - d = C.score s) ∧ ∀ n, C.total n = c * ((K + 1) ^ n : Nat) - d * (x ^ n : Nat) := by
  by_cases h1 : ∀ d, C.step C.start d = C.start
  · -- it never leaves its first memory
    have all : ∀ run, C.after run = C.start := fun run => by induction run with
      | nil => rfl
      | cons d run ih => show C.step (C.after run) d = _; rw [ih, h1]
    exact ⟨C.score C.start, 0, 0, by omega, by omega, ⟨_, rfl⟩, ⟨_, Int.sub_zero _⟩, fun n => by rw [constant C _ (fun run => congrArg C.score (all run)) n]; omega⟩
  · obtain ⟨d1, hd1⟩ : ∃ d, C.step C.start d ≠ C.start := Classical.not_forall.1 h1
    have up : C.score C.start ≤ C.score (!C.start) := by
      have := never [] d1
      rw [show C.after [d1] = !C.start from not_start hd1] at this; exact this
    by_cases h2 : ∀ d, C.step (!C.start) d = !C.start
    · -- it waits, then jumps for good
      have lt : idle C < (List.finRange (K + 1)).length := by
        rw [idle, List.length_filter_lt_length_iff_exists]
        exact ⟨d1, List.mem_ofFn.2 ⟨d1, rfl⟩, by simpa using hd1⟩
      rw [List.length_finRange] at lt
      refine ⟨C.score (!C.start), C.score (!C.start) - C.score C.start, idle C, by omega, by omega, ⟨_, rfl⟩, ⟨C.start, by omega⟩, fun n => ?_⟩
      have := two_values (fun run => C.after run == C.start) (C.score C.start) (C.score (!C.start)) (runs (K + 1) n)
      rw [still_waiting C h2, (every_run_once (K + 1) n).2.2] at this
      rw [← this, LuckyLoop.total]
      congr 1
      refine List.map_congr_left fun run _ => ?_
      by_cases hr : C.after run = C.start
      · rw [if_pos (by simpa using hr), hr]
      · rw [if_neg (by simpa using hr), not_start hr]
    · -- it can go both ways, so its two scores are equal
      obtain ⟨d2, hd2⟩ : ∃ d, C.step (!C.start) d ≠ !C.start := Classical.not_forall.1 h2
      have down : C.score (!C.start) ≤ C.score C.start := by
        have := never [d1] d2
        have e1 : C.after [d1] = !C.start := not_start hd1
        have e2 : C.after [d2, d1] = C.start := by show C.step (C.after [d1]) d2 = _; rw [e1, not_start hd2, Bool.not_not]
        rwa [e1, e2] at this
      have same : ∀ s, C.score s = C.score C.start := fun s => by
        by_cases hs : s = C.start
        · rw [hs]
        · rw [not_start hs]; omega
      exact ⟨C.score C.start, 0, 0, by omega, by omega, ⟨_, rfl⟩, ⟨_, Int.sub_zero _⟩, fun n => by rw [constant C _ (fun run => same _) n]; omega⟩

/-- Once M * K^n drops below (K+1)^n it stays below. -/
theorem stays_small {K M H : Nat} (small : M * K ^ H < (K + 1) ^ H) {n : Nat} (hn : H ≤ n) : M * K ^ n < (K + 1) ^ n := by
  induction hn with
  | refl => exact small
  | @step n _ ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ K)) (Nat.mul_lt_mul_of_pos_right ih (Nat.succ_pos K))

/-- The same is true of any slower-waiting pair y < x ≤ K. -/
theorem slower {K M H x y : Nat} (small : M * K ^ H < (K + 1) ^ H) (hx : x ≤ K) (hy : y < x) : M * y ^ H < x ^ H := by
  have pos : 0 < x ^ H := Nat.pow_pos (by omega)
  have step : y * (K + 1) ≤ x * K := by
    have : (y + 1) * K ≤ x * K := Nat.mul_le_mul_right _ hy
    rw [Nat.add_mul] at this; rw [Nat.mul_add]; omega
  refine Nat.lt_of_mul_lt_mul_right (a := (K + 1) ^ H) ?_
  calc M * y ^ H * (K + 1) ^ H = M * (y * (K + 1)) ^ H := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ M * (x * K) ^ H := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step H)
    _ = x ^ H * (M * K ^ H) := by rw [Nat.mul_pow, Nat.mul_left_comm]
    _ < x ^ H * (K + 1) ^ H := Nat.mul_lt_mul_of_pos_left small pos

/-- Scores are whole numbers from 0 to M. -/
def Within {k : Nat} (M : Nat) (A : LuckyLoop Bool k) : Prop := ∀ s, 0 ≤ A.score s ∧ A.score s ≤ M

/-- On a fixed scoring scale there IS a safe watching time. If A is not behind at generation H, it is never behind from H on. -/
theorem safe_watch {K M H : Nat} (small : M * K ^ H < (K + 1) ^ H) (A B : LuckyLoop Bool (K + 1)) (nA : NeverSlips A) (nB : NeverSlips B)
    (wA : Within M A) (wB : Within M B) (now : B.total H ≤ A.total H) : ∀ n, H ≤ n → B.total n ≤ A.total n := by
  obtain ⟨c, d, x, hx, hd, ⟨s1, e1⟩, ⟨s2, e2⟩, tA⟩ := shape A nA
  obtain ⟨c', d', y, hy, hd', ⟨s3, e3⟩, ⟨s4, e4⟩, tB⟩ := shape B nB
  have := wA s1; have := wA s2; have := wB s3; have := wB s4
  -- turn the two drops into whole numbers from 0 to M
  obtain ⟨p, rfl⟩ : ∃ p : Nat, d = p := ⟨d.toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : Nat, d' = q := ⟨d'.toNat, by omega⟩
  have hp : p ≤ M := by omega
  have hq : q ≤ M := by omega
  rw [tA, tB] at now
  intro n hn
  rw [tA, tB]
  have big := stays_small small hn
  have low : ∀ {r z m : Nat}, r ≤ M → z ≤ K → r * z ^ m ≤ M * K ^ m := fun hr hz => Nat.mul_le_mul hr (Nat.pow_le_pow_left hz _)
  have a1 := low (m := H) hq hy
  have a2 := low (m := n) hp hx
  rcases Int.lt_trichotomy c c' with lt | rfl | gt
  · -- A's final score is lower. Then it was already behind at H.
    exfalso
    have : (c + 1) * ((K + 1) ^ H : Nat) ≤ c' * ((K + 1) ^ H : Nat) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have g1 : (q : Int) * (y ^ H : Nat) = ((q * y ^ H : Nat) : Int) := by simp
    have g2 : (0 : Int) ≤ (p : Int) * (x ^ H : Nat) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.add_mul] at this
    omega
  · -- Equal final scores: the one that waits longer decides, and that shows by H.
    have g : ∀ m, (p : Int) * (x ^ m : Nat) = ((p * x ^ m : Nat) : Int) := fun m => by simp
    have g' : ∀ m, (q : Int) * (y ^ m : Nat) = ((q * y ^ m : Nat) : Int) := fun m => by simp
    rw [g, g'] at *
    have now : p * x ^ H ≤ q * y ^ H := by omega
    suffices p * x ^ n ≤ q * y ^ n by omega
    rcases Nat.lt_or_ge y x with hyx | hxy
    · have f := slower small hx hyx
      have f2 : q * y ^ H ≤ M * y ^ H := Nat.mul_le_mul_right _ hq
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · simp
      · have : 1 * x ^ H ≤ p * x ^ H := Nat.mul_le_mul_right _ hp0
        omega
    · clear big a1 a2
      induction hn with
      | refl => exact now
      | step _ ih => rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul ih hxy
  · -- A's final score is higher. From H on, its drop is too small to matter.
    have : (c' + 1) * ((K + 1) ^ n : Nat) ≤ c * ((K + 1) ^ n : Nat) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have g1 : (p : Int) * (x ^ n : Nat) = ((p * x ^ n : Nat) : Int) := by simp
    have g2 : (0 : Int) ≤ (q : Int) * (y ^ n : Nat) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.add_mul] at this
    omega

/-- `m` is the smallest number with property `P`. -/
def Smallest (P : Nat → Prop) (m : Nat) : Prop := P m ∧ ∀ h, P h → m ≤ h

/-- RESULT 2. The exact watching time with luck. Two memories each, scores that never drop and lie in 0 to M, k = K + 1 equally likely draws.
Watch up to the first generation H at which M * (1 - 1/k)^H is below 1, and no less. That is about k times ln M. -/
theorem exact_with_luck (K M : Nat) (hM : 0 < M) (H : Nat) (first : Smallest (fun h => M * K ^ h < (K + 1) ^ h) H) :
    Smallest (fun h => ∀ A B : LuckyLoop Bool (K + 1), NeverSlips A → NeverSlips B → Within M A → Within M B →
      (∀ n, n ≤ h → B.total n ≤ A.total n) → ∀ n, B.total n ≤ A.total n) H := by
  refine ⟨fun A B nA nB wA wB seen n => ?_, fun h enough => ?_⟩
  · rcases Nat.le_total n H with hn | hn
    · exact seen n hn
    · exact safe_watch first.1 A B nA nB wA wB (seen H (Nat.le_refl H)) n hn
  · -- A always scores M - 1. B scores 0 until its chance comes up, and M from then on.
    refine Nat.le_of_not_lt fun short => ?_
    have lead : ∀ n, (lateBloomer K M).total n ≤ (steady K (M - 1)).total n ↔ (K + 1) ^ n ≤ M * K ^ n := fun n => by
      rw [late_total, steady_total, Int.sub_mul, show (M : Int) * (K ^ n : Nat) = ((M * K ^ n : Nat) : Int) by simp]; omega
    have early : ∀ n, n ≤ h → (K + 1) ^ n ≤ M * K ^ n := fun n hn => Nat.le_of_not_lt fun c => by have := first.2 n c; omega
    have beaten := enough (steady K (M - 1)) (lateBloomer K M) (fun _ _ => Int.le_refl _) (late_never_slips K (by omega)) (fun _ => ⟨by show (0 : Int) ≤ M - 1; omega, by show (M : Int) - 1 ≤ M; omega⟩)
      (fun s => by show 0 ≤ (if s then (M : Int) else 0) ∧ (if s then (M : Int) else 0) ≤ M; cases s <;> simp) (fun n hn => (lead n).2 (early n hn)) H
    exact Nat.not_lt.2 ((lead H).1 beaten) first.1

/-- With a fair coin (k = 2) and whole-number scores from 0 to 100, generation 7 settles it, and generation 6 does not. -/
theorem percent_and_coin : Smallest (fun h => ∀ A B : LuckyLoop Bool 2, NeverSlips A → NeverSlips B → Within 100 A → Within 100 B →
    (∀ n, n ≤ h → B.total n ≤ A.total n) → ∀ n, B.total n ≤ A.total n) 7 :=
  exact_with_luck 1 100 (by decide) 7 ⟨by decide, fun h hh => Nat.le_of_not_lt fun c => by
    have : ∀ h, h < 7 → ¬ (100 * 1 ^ h < (1 + 1) ^ h) := by decide
    exact this h c hh⟩

end Luck

#print axioms Luck.rare_luck_defeats_watching
#print axioms Luck.exact_with_luck
