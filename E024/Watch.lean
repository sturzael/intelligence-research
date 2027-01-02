/-
# How long must you watch an improver?

Lean 4.24.0, no Mathlib. Plain-English guide: README.md. The main results are marked RESULT 1 to 5.

A loop here is CLOSED: what it remembers next depends only on what it remembers now, and its score depends only on that.
No luck and no outside input, unless you count them as part of the memory. `N` counts every possible content of the memory,
so k yes/no bits mean N = 2^k. Generation 0 is the start.
-/
namespace Watch

structure Loop (S : Type) where
  start : S
  step : S → S
  score : S → Int

/-- What the loop remembers after `n` generations. -/
def Loop.after {S : Type} (A : Loop S) : Nat → S
  | 0 => A.start
  | n + 1 => A.step (A.after n)

/-- The loop's score at generation `n`. -/
def Loop.track {S : Type} (A : Loop S) (n : Nat) : Int := A.score (A.after n)

/-- The two scores are equal at every generation, forever. -/
def Same {S T : Type} (A : Loop S) (B : Loop T) : Prop := ∀ n, A.track n = B.track n

/-- A scores at least as well as B at every generation, forever. -/
def NeverBehind {S T : Type} (A : Loop S) (B : Loop T) : Prop := ∀ n, B.track n ≤ A.track n

/-- The loop's score never drops. -/
def NeverSlips {S : Type} (A : Loop S) : Prop := ∀ n, A.track n ≤ A.track (n + 1)

/-- `m` is the smallest number with property `P`. -/
def Smallest (P : Nat → Prop) (m : Nat) : Prop := P m ∧ ∀ h, P h → m ≤ h

/-! ## 1. A loop with a fixed memory ends up going in circles -/

/-- N + 1 visits to N places visit some place twice. -/
theorem pigeonhole : ∀ (N : Nat) (f : Nat → Nat), (∀ i, i ≤ N → f i < N) → ∃ i j, i < j ∧ j ≤ N ∧ f i = f j
  | 0, _, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | N + 1, f, h => by
    by_cases hit : ∃ i, i ≤ N ∧ f i = f (N + 1)
    · obtain ⟨i, hi, e⟩ := hit
      exact ⟨i, N + 1, by omega, by omega, e⟩
    · have miss : ∀ i, i ≤ N → f i ≠ f (N + 1) := fun i hi e => hit ⟨i, hi, e⟩
      -- The last place visited was never used before. Close it up: N + 1 visits to N places remain.
      obtain ⟨i, j, hij, hj, e⟩ := pigeonhole N (fun i => if f i < f (N + 1) then f i else f i - 1) (by
        intro i hi
        have := h i (by omega); have := h (N + 1) (by omega); have := miss i hi
        dsimp only; split <;> omega)
      have := miss i (by omega); have := miss j hj
      exact ⟨i, j, hij, by omega, by split at e <;> split at e <;> omega⟩

/-- The same memory at two moments means the same future from both. -/
theorem same_future {S : Type} (A : Loop S) {i j : Nat} (e : A.after i = A.after j) : ∀ d, A.after (i + d) = A.after (j + d)
  | 0 => e
  | d + 1 => congrArg A.step (same_future A e d)

/-- A run-up of `a` generations, then laps of `p`, with a + p ≤ N. Waiting `c` whole laps changes nothing. -/
theorem circles {N : Nat} (A : Loop (Fin N)) : ∃ a p, 0 < p ∧ a + p ≤ N ∧ ∀ n c, a ≤ n → A.after (n + p * c) = A.after n := by
  obtain ⟨i, j, hij, hj, e⟩ := pigeonhole N (fun n => (A.after n).val) fun n _ => (A.after n).isLt
  have lap : ∀ n, i ≤ n → A.after (n + (j - i)) = A.after n := fun n hn => by
    have := same_future A (Fin.ext e.symm) (n - i)
    rwa [show j + (n - i) = n + (j - i) by omega, show i + (n - i) = n by omega] at this
  refine ⟨i, j - i, by omega, by omega, fun n c hn => ?_⟩
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ← Nat.add_assoc, lap _ (by omega), ih]

/-- Every memory the loop ever holds, it already held before generation N. -/
theorem seen_before {N : Nat} (A : Loop (Fin N)) (n : Nat) : ∃ m, m < N ∧ A.after m = A.after n := by
  obtain ⟨a, p, hp, hap, lap⟩ := circles A
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < N
    · exact ⟨n, hn, rfl⟩
    · obtain ⟨m, hm, e⟩ := ih (n - p) (by omega)
      have := lap (n - p) 1 (by omega)
      rw [Nat.mul_one, Nat.sub_add_cancel (by omega)] at this
      exact ⟨m, hm, e.trans this.symm⟩

/-! ## 2. Write down the scores: 2N - 1 generations settle it -/

/-- The first `n` scores added up. -/
def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum f n + f n

/-- Once a loop goes round in laps of `p`, every stretch of `p` generations adds the same amount. -/
theorem same_gain {f : Nat → Int} {i p : Nat} (laps : ∀ n, i ≤ n → f (n + p) = f n) {n : Nat} (hn : i ≤ n) :
    sum f (n + p) - sum f n = sum f (i + p) - sum f i := by
  induction hn with
  | refl => rfl
  | @step n hn ih => have := laps n hn; rw [Nat.succ_add]; simp only [sum]; omega

/-- Loops with M and N memories whose scores agree for M + N - 1 generations agree forever. -/
theorem same_enough {M N : Nat} (A : Loop (Fin M)) (B : Loop (Fin N)) (seen : ∀ n, n < M + N - 1 → A.track n = B.track n) : Same A B := by
  obtain ⟨i, p, hp, hi, lapA⟩ := circles A
  obtain ⟨j, q, hq, hj, lapB⟩ := circles B
  have lapsA : ∀ n, i ≤ n → A.track (n + p) = A.track n := fun n hn => congrArg A.score (Nat.mul_one p ▸ lapA n 1 hn)
  have lapsB : ∀ n, j ≤ n → B.track (n + q) = B.track n := fun n hn => congrArg B.score (Nat.mul_one q ▸ lapB n 1 hn)
  have totals : ∀ n, sum A.track n = sum B.track n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => rfl
      | n + 1 =>
        by_cases early : n < M + N - 1
        · simp only [sum, ih n (by omega), seen n early]
        · -- Both totals T obey T(s+p+q) = T(s+p) + T(s+q) - T(s), and already agree on the right-hand side.
          obtain ⟨s, hs⟩ : ∃ s, n + 1 = s + p + q := ⟨n + 1 - p - q, by omega⟩
          have a0 := same_gain lapsA (n := s) (by omega); have a1 := same_gain lapsA (n := s + q) (by omega)
          have b0 := same_gain lapsB (n := s) (by omega); have b1 := same_gain lapsB (n := s + p) (by omega)
          have := ih s (by omega); have := ih (s + p) (by omega); have := ih (s + q) (by omega)
          rw [Nat.add_right_comm] at a1
          rw [hs]
          omega
  intro n
  have now := totals n
  have next := totals (n + 1)
  simp only [sum] at next
  omega

/-- The lapper goes round a circle of N memories and scores 1 once a lap, at generations N - 2, 2N - 2 and so on. -/
def lapper (N : Nat) (hN : 0 < N) : Loop (Fin N) where
  start := ⟨0, hN⟩
  step s := ⟨(s.val + 1) % N, Nat.mod_lt _ hN⟩
  score s := if (s.val + 2) % N = 0 then 1 else 0

/-- The stopper copies the lapper for N - 1 generations, then sticks on its last memory and scores 0 forever. -/
def stopper (N : Nat) (hN : 0 < N) : Loop (Fin N) where
  start := ⟨0, hN⟩
  step s := ⟨min (s.val + 1) (N - 1), by omega⟩
  score s := if s.val + 1 < N then (lapper N hN).track s.val else 0

theorem lapper_track (N : Nat) (hN : 0 < N) (n : Nat) : (lapper N hN).track n = if (n + 2) % N = 0 then 1 else 0 := by
  have place : ((lapper N hN).after n).val = n % N := by
    induction n with
    | zero => exact (Nat.zero_mod N).symm
    | succ n ih => show (_ + 1) % N = _; rw [ih, Nat.mod_add_mod]
  show (if (_ + 2) % N = 0 then _ else _) = _
  rw [place, Nat.mod_add_mod]

theorem stopper_track (N : Nat) (hN : 0 < N) (n : Nat) : (stopper N hN).track n = if n + 1 < N then (lapper N hN).track n else 0 := by
  have place : ((stopper N hN).after n).val = min n (N - 1) := by
    induction n with
    | zero => exact (Nat.zero_min _).symm
    | succ n ih => show min (_ + 1) (N - 1) = _; omega
  show (if _ + 1 < N then (lapper N hN).track _ else _) = _
  rw [place]
  by_cases early : n + 1 < N
  · rw [Nat.min_eq_left (by omega)]
  · rw [if_neg (by omega), if_neg early]

/-- The lapper and the stopper agree for 2N - 2 generations and differ at the next one. -/
theorem same_not_enough (N : Nat) (hN : 0 < N) : ∃ A B : Loop (Fin N), (∀ n, n < 2 * N - 2 → A.track n = B.track n) ∧ A.track (2 * N - 2) ≠ B.track (2 * N - 2) := by
  refine ⟨lapper N hN, stopper N hN, fun n hn => ?_, ?_⟩
  · rw [stopper_track]
    split
    · rfl
    · rw [lapper_track, if_neg]
      intro e
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero e
      have : c < 2 := Nat.lt_of_mul_lt_mul_left (a := N) (by omega)
      have : 1 < c := Nat.lt_of_mul_lt_mul_left (a := N) (by omega)
      omega
  · rw [stopper_track, if_neg (by omega), lapper_track, show 2 * N - 2 + 2 = N * 2 by omega, Nat.mul_mod_right, if_pos rfl]
    decide

/-- RESULT 1a. To be certain that two loops score the same forever, watch exactly 2N - 1 generations. (Moore, 1956.) -/
theorem same_exact (N : Nat) (hN : 0 < N) :
    Smallest (fun h => ∀ A B : Loop (Fin N), (∀ n, n < h → A.track n = B.track n) → Same A B) (2 * N - 1) :=
  ⟨fun A B seen => same_enough A B fun n hn => seen n (by omega), fun h enough => by
    obtain ⟨A, B, agree, differ⟩ := same_not_enough N hN
    exact Nat.le_of_not_lt fun short => differ (enough A B (fun n hn => agree n (by omega)) _)⟩

/-- Two people watch different pairs of loops and write down the same SCORES for `h` generations.
Must they agree on whether the first loop ever falls behind? -/
def ScoresSettle (N h : Nat) : Prop := ∀ A B A' B' : Loop (Fin N),
  (∀ n, n < h → A.track n = A'.track n ∧ B.track n = B'.track n) → (NeverBehind A B ↔ NeverBehind A' B')

/-- RESULT 1b. Written-down scores settle "does A ever fall behind B?" after exactly 2N - 1 generations. -/
theorem scores_exact (N : Nat) (hN : 0 < N) : Smallest (ScoresSettle N) (2 * N - 1) := by
  constructor
  · intro A B A' B' seen
    have a := (same_exact N hN).1 A A' fun n hn => (seen n hn).1
    have b := (same_exact N hN).1 B B' fun n hn => (seen n hn).2
    exact ⟨fun nb n => by rw [← a n, ← b n]; exact nb n, fun nb n => by rw [a n, b n]; exact nb n⟩
  · intro h settles
    refine (same_exact N hN).2 h fun A B agree n => Int.le_antisymm ?_ ?_
    · exact (settles A A B A fun n hn => ⟨agree n hn, rfl⟩).1 (fun _ => Int.le_refl _) n
    · exact (settles A A A B fun n hn => ⟨rfl, agree n hn⟩).1 (fun _ => Int.le_refl _) n

/-! ## 3. Write down only who was ahead: N(N-1) + 1 -/

/-- If the lap lengths differ, `a` generations plus q laps of length p fit into the watching time. -/
theorem fits {k a p q : Nat} (hp : a + p ≤ k + 1) (hq : 0 < q) (hq' : q ≤ k + 1) (hne : p ≠ q) : a + p * q ≤ (k + 1) * k + 1 := by
  rcases Nat.lt_or_ge k p with h | h
  · have : p * q ≤ (k + 1) * k := Nat.mul_le_mul (by omega) (by omega)
    omega
  · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have : p * r ≤ k * k := Nat.mul_le_mul h (by omega)
    rw [Nat.mul_succ, Nat.succ_mul]
    omega

/-- Every pair of memories the two loops are ever in together has already come up by generation (k+1)k. -/
theorem pair_seen_before {k : Nat} (A B : Loop (Fin (k + 1))) (n : Nat) :
    ∃ m, m < (k + 1) * k + 1 ∧ A.after m = A.after n ∧ B.after m = B.after n := by
  obtain ⟨a, L, hL, haL, back⟩ : ∃ a L, 0 < L ∧ a + L ≤ (k + 1) * k + 1 ∧ ∀ n, a ≤ n → A.after (n + L) = A.after n ∧ B.after (n + L) = B.after n := by
    obtain ⟨a, p, hp, hap, hA⟩ := circles A
    obtain ⟨b, q, hq, hbq, hB⟩ := circles B
    by_cases hpq : p = q
    · subst hpq
      have : k ≤ (k + 1) * k := Nat.le_mul_of_pos_left k (by omega)
      exact ⟨max a b, p * 1, by omega, by omega, fun n hn => ⟨hA n 1 (by omega), hB n 1 (by omega)⟩⟩
    · -- q laps of A take exactly as long as p laps of B
      have ha := fits hap hq (by omega) hpq
      have hb := fits hbq hp (by omega) (Ne.symm hpq)
      rw [Nat.mul_comm q p] at hb
      exact ⟨max a b, p * q, Nat.mul_pos hp hq, by omega, fun n hn => ⟨hA n q (by omega), Nat.mul_comm q p ▸ hB n p (by omega)⟩⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < (k + 1) * k + 1
    · exact ⟨n, hn, rfl, rfl⟩
    · obtain ⟨m, hm, eA, eB⟩ := ih (n - L) (by omega)
      have := back (n - L) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact ⟨m, hm, eA.trans this.1.symm, eB.trans this.2.symm⟩

/-- A clock with r positions: each generation moves the hand on by one. -/
def clock {N r : Nat} (hr : 0 < r) (hrN : r ≤ N) (start : Fin N) (score : Fin N → Int) : Loop (Fin N) where
  start := start
  step s := ⟨(s + 1) % r, Nat.lt_of_lt_of_le (Nat.mod_lt _ hr) hrN⟩
  score := score

theorem clock_shows {N r : Nat} (hr : 0 < r) (hrN : r ≤ N) (start : Fin N) (score : Fin N → Int) :
    ∀ n, 0 < n → (clock hr hrN start score).after n = ⟨(start + n) % r, Nat.lt_of_lt_of_le (Nat.mod_lt _ hr) hrN⟩
  | 1, _ => rfl
  | n + 2, _ => by
    show (clock hr hrN start score).step ((clock hr hrN start score).after (n + 1)) = _
    rw [clock_shows hr hrN start score (n + 1) (by omega)]
    exact Fin.ext (Nat.mod_add_mod _ _ _)

/-- Two clocks, with k+1 and k positions. A is strictly ahead for (k+1)k generations, then strictly behind. -/
theorem late_failure (k : Nat) : ∃ A B : Loop (Fin (k + 1)), (∀ n, n < (k + 1) * k → B.track n < A.track n) ∧ A.track ((k + 1) * k) < B.track ((k + 1) * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨⟨0, id, fun _ => 0⟩, ⟨0, id, fun _ => 1⟩, fun n hn => absurd hn (Nat.not_lt_zero n), by decide⟩
  -- A scores twice what it shows. B starts on its spare memory and scores 1 minus twice what it shows. A is behind only when both show 0.
  let A : Loop (Fin (k + 1)) := clock (by omega) (Nat.le_refl (k + 1)) 0 fun s => 2 * s.val
  let B : Loop (Fin (k + 1)) := clock hk (Nat.le_succ k) (Fin.last k) fun s => 1 - 2 * s.val
  have trackA : ∀ n, 0 < n → A.track n = 2 * ((0 + n) % (k + 1) : Nat) := fun n hn => congrArg A.score (clock_shows _ _ _ _ n hn)
  have trackB : ∀ n, 0 < n → B.track n = 1 - 2 * ((k + n) % k : Nat) := fun n hn => congrArg B.score (clock_shows _ _ _ _ n hn)
  simp only [Nat.zero_add, Nat.add_mod_left] at trackA trackB
  refine ⟨A, B, fun n hn => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | h0
    · show 1 - 2 * (k : Int) < 2 * 0
      omega
    · rw [trackA n h0, trackB n h0]
      have : ¬ (n % (k + 1) = 0 ∧ n % k = 0) := fun ⟨ha, hb⟩ => by
        have co : Nat.Coprime (k + 1) k := by simp [Nat.Coprime]
        have := Nat.le_of_dvd h0 (co.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb))
        omega
      omega
  · have h0 : 0 < (k + 1) * k := Nat.mul_pos (by omega) hk
    rw [trackA _ h0, trackB _ h0, Nat.mul_mod_right, Nat.mul_mod_left]
    decide

/-- The same two people, but each writes down only the VERDICT: ahead, level or behind. -/
def VerdictsSettle (N h : Nat) : Prop := ∀ A B A' B' : Loop (Fin N),
  (∀ n, n < h → compare (A.track n) (B.track n) = compare (A'.track n) (B'.track n)) → (NeverBehind A B ↔ NeverBehind A' B')

theorem level_or_ahead {a b a' b' : Int} (e : compare a b = compare a' b') : b ≤ a ↔ b' ≤ a' := by
  simp only [← Int.not_lt, ← Int.compare_eq_lt, e]

/-- RESULT 2. Written-down verdicts settle the same question only after exactly N(N-1) + 1 generations. -/
theorem verdicts_exact (N : Nat) (hN : 0 < N) : Smallest (VerdictsSettle N) (N * (N - 1) + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  show Smallest (VerdictsSettle (k + 1)) ((k + 1) * k + 1)
  have enough : ∀ A B : Loop (Fin (k + 1)), (∀ n, n < (k + 1) * k + 1 → B.track n ≤ A.track n) → NeverBehind A B := fun A B seen n => by
    obtain ⟨m, hm, eA, eB⟩ := pair_seen_before A B n
    simpa [Loop.track, eA, eB] using seen m hm
  refine ⟨fun A B A' B' same => ⟨fun nb => enough A' B' fun n hn => (level_or_ahead (same n hn)).1 (nb n),
    fun nb => enough A B fun n hn => (level_or_ahead (same n hn)).2 (nb n)⟩, fun h settles => ?_⟩
  obtain ⟨A, B, ahead, behind⟩ := late_failure k
  refine Nat.lt_of_not_le fun short => ?_
  have never := (settles ⟨0, id, fun _ => 1⟩ ⟨0, id, fun _ => 0⟩ A B fun n hn => by
    rw [Int.compare_eq_gt.2 (ahead n (by omega))]; rfl).1 (fun _ => by show (0 : Int) ≤ 1; decide) ((k + 1) * k)
  omega

/-! ## 4. If the leader never slips back: only the challenger's memory counts -/

theorem never_slips_rises {S : Type} (A : Loop S) (h : NeverSlips A) {m n : Nat} (hmn : m ≤ n) : A.track m ≤ A.track n := by
  induction hmn with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans ih (h _)

/-- RESULT 3. If you already know that A's score never drops, watch exactly N generations, where N is B's number of memories.
A's own memory can be any size, even unlimited, and B can do anything. -/
theorem leader_exact (N : Nat) (hN : 0 < N) :
    Smallest (fun h => ∀ (S : Type) (A : Loop S) (B : Loop (Fin N)), NeverSlips A → (∀ n, n < h → B.track n ≤ A.track n) → NeverBehind A B) N := by
  constructor
  · intro S A B hA seen n
    by_cases hn : n < N
    · exact seen n hn
    · obtain ⟨m, hm, e⟩ := seen_before B n
      calc B.track n = B.track m := congrArg B.score e.symm
        _ ≤ A.track m := seen m hm
        _ ≤ A.track n := never_slips_rises A hA (by omega)
  · -- B is a late bloomer: it scores 0 until it reaches its last memory, at generation N - 1.
    intro h enough
    refine Nat.le_of_not_lt fun short => ?_
    let B : Loop (Fin N) := ⟨⟨0, hN⟩, fun s => ⟨min (s.val + 1) (N - 1), by omega⟩, fun s => if s.val = N - 1 then 1 else 0⟩
    have place : ∀ n, (B.after n).val = min n (N - 1) := fun n => by
      induction n with
      | zero => exact (Nat.zero_min _).symm
      | succ n ih => show min ((B.after n).val + 1) (N - 1) = _; omega
    have score : ∀ n, B.track n = if min n (N - 1) = N - 1 then 1 else 0 := fun n => by show (if (B.after n).val = N - 1 then (1 : Int) else 0) = _; rw [place]
    have beaten := enough Unit ⟨(), id, fun _ => 0⟩ B (fun _ => Int.le_refl _) (fun n hn => by rw [score, if_neg (by omega)]; exact Int.le_refl _) (N - 1)
    rw [score, if_pos (by omega)] at beaten
    exact absurd (show (1 : Int) ≤ 0 from beaten) (by decide)

/-! ## 5. Unlimited memory: watching never settles it, and a proof can -/

theorem counter_after (f : Nat → Int) : ∀ n, (Loop.mk 0 (· + 1) f : Loop Nat).after n = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (counter_after f n)

/-- RESULT 4a. Whatever two loops you have watched, for however long, two others give exactly the same scores so far,
and from then on the first is behind forever. -/
theorem no_watch_is_enough {S T : Type} (A : Loop S) (B : Loop T) (h : Nat) :
    ∃ A' B' : Loop Nat, (∀ n, n < h → A'.track n = A.track n ∧ B'.track n = B.track n) ∧ ∀ n, h ≤ n → A'.track n < B'.track n := by
  refine ⟨⟨0, (· + 1), fun n => if n < h then A.track n else 0⟩, ⟨0, (· + 1), fun n => if n < h then B.track n else 1⟩, fun n hn => ?_, fun n hn => ?_⟩
  · simp [Loop.track, counter_after, hn]
  · simp [Loop.track, counter_after, Nat.not_lt.2 hn]

/-- A certificate: something true of the two memories at the start, that every generation preserves, and that rules out A scoring below B. -/
structure Certificate {S T : Type} (A : Loop S) (B : Loop T) where
  holds : S → T → Prop
  start : holds A.start B.start
  step : ∀ s t, holds s t → holds (A.step s) (B.step t)
  safe : ∀ s t, holds s t → B.score t ≤ A.score s

/-- RESULT 4b. A certificate settles it forever with no watching, and one exists whenever A really never falls behind.
This does not say anyone can FIND one. See `goldbach`. -/
theorem certificate_enough {S T : Type} (A : Loop S) (B : Loop T) : Nonempty (Certificate A B) ↔ NeverBehind A B := by
  constructor
  · intro ⟨c⟩ n
    have all : ∀ n, c.holds (A.after n) (B.after n) := fun n => by
      induction n with
      | zero => exact c.start
      | succ n ih => exact c.step _ _ ih
    exact c.safe _ _ (all n)
  · intro h
    exact ⟨⟨fun s t => ∃ n, s = A.after n ∧ t = B.after n, ⟨0, rfl, rfl⟩,
      fun s t ⟨n, a, b⟩ => ⟨n + 1, congrArg A.step a, congrArg B.step b⟩, fun s t ⟨n, a, b⟩ => by rw [a, b]; exact h n⟩⟩

/-- A worked example with unlimited memory. A doubles and B adds one. "B's number is smaller than A's" is a certificate. -/
theorem doubling_beats_counting : NeverBehind (⟨1, (2 * ·), fun s => s⟩ : Loop Nat) (⟨0, (· + 1), fun t => t⟩ : Loop Nat) :=
  (certificate_enough _ _).1 ⟨⟨fun s t => t < s, Nat.zero_lt_one, fun s t h => by show t + 1 < 2 * s; omega, fun s t h => by show (t : Int) ≤ s; omega⟩⟩

/-- For two loops that merely count, a certificate exists exactly when a checkable claim holds for every number. -/
theorem certificate_is_any_forall (p : Nat → Bool) :
    Nonempty (Certificate (⟨0, (· + 1), fun _ => 0⟩ : Loop Nat) (⟨0, (· + 1), fun n => if p n then 0 else 1⟩ : Loop Nat)) ↔ ∀ n, p n = true := by
  rw [certificate_enough]
  constructor
  · intro h n
    have := h n
    simp only [Loop.track, counter_after] at this
    cases e : p n with
    | true => rfl
    | false => rw [e] at this; exact absurd (show (1 : Int) ≤ 0 from this) (by decide)
  · intro h n
    simp [Loop.track, counter_after, h n]

def prime (n : Nat) : Bool := 2 ≤ n && (List.range n).all fun d => d < 2 || n % d != 0
/-- 2n + 4 is a sum of two primes. -/
def twoPrimes (n : Nat) : Bool := (List.range (2 * n + 5)).any fun p => prime p && prime (2 * n + 4 - p)
/-- So finding a certificate can be as hard as an open problem: this one exists exactly when Goldbach's conjecture (1742) is true. -/
theorem goldbach : Nonempty (Certificate (⟨0, (· + 1), fun _ => 0⟩ : Loop Nat) (⟨0, (· + 1), fun n => if twoPrimes n then 0 else 1⟩ : Loop Nat)) ↔ ∀ n, twoPrimes n = true :=
  certificate_is_any_forall twoPrimes

/-! ## 6. What choosing protects -/

/-- A line of versions. Each generation makes a changed copy and keeps it or not. The number is a trait, such as "how well it improves". -/
def line (first : Int) (change : Nat → Int → Int) (keep : Nat → Int → Int → Bool) : Nat → Int
  | 0 => first
  | g + 1 => let old := line first change keep g; if keep g old (change g old) then change g old else old

/-- RESULT 5a. Keep a changed copy only if its descendants do better on the same test. If a better trait never gives worse descendants,
then the trait never falls, WHATEVER the changes are and even if the test differs every generation. -/
theorem descendants_protect (first : Int) (change : Nat → Int → Int) (descendants : Nat → Int → Int)
    (up : ∀ g x y, x ≤ y → descendants g x ≤ descendants g y) (g : Nat) :
    line first change (fun g old new => decide (descendants g old < descendants g new)) g ≤
      line first change (fun g old new => decide (descendants g old < descendants g new)) (g + 1) := by
  show _ ≤ (if decide (_ < _) = true then _ else _)
  split
  · rename_i h
    exact Int.le_of_lt (Int.lt_of_not_ge fun c => absurd (up g _ _ c) (Int.not_le.2 (of_decide_eq_true h)))
  · exact Int.le_refl _

/-- RESULT 5b. If the choice never looks at the trait, and each change costs 1, the trait falls by exactly the number of accepted copies. -/
theorem blind_does_not_protect (first : Int) (verdict : Nat → Bool) :
    ∀ g, line first (fun _ old => old - 1) (fun g _ _ => verdict g) g = first - (((List.range g).filter verdict).length : Nat)
  | 0 => by simp [line]
  | g + 1 => by
    show (if verdict g = true then _ else _) = _
    rw [blind_does_not_protect first verdict g, List.range_succ, List.filter_append, List.length_append]
    cases h : verdict g <;> simp [h] <;> omega

end Watch

#print axioms Watch.same_exact
#print axioms Watch.scores_exact
#print axioms Watch.verdicts_exact
#print axioms Watch.leader_exact
#print axioms Watch.no_watch_is_enough
#print axioms Watch.certificate_enough
#print axioms Watch.doubling_beats_counting
#print axioms Watch.goldbach
#print axioms Watch.descendants_protect
#print axioms Watch.blind_does_not_protect
