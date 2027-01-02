import Model
/-! Counting, rounding, and "who heard whom" turned into three numbers. Lean 4.24.0, no Mathlib. -/
namespace Machines
variable {n d : Nat}

/-! ### Counting -/
theorem count_succ (P : Fin (n + 1) → Bool) : count P = (if P 0 then 1 else 0) + count (fun i => P i.succ) := by
  simp only [count, List.finRange_succ, List.countP_cons, List.countP_map]; exact Nat.add_comm _ _
theorem count_congr {P Q : Fin n → Bool} (h : ∀ i, P i = Q i) : count P = count Q := by rw [funext h]
theorem count_le (P : Fin n → Bool) : count P ≤ n := by
  have := List.countP_le_length (p := P) (l := List.finRange n); simpa [count] using this
theorem count_mono {P Q : Fin n → Bool} (h : ∀ i, P i = true → Q i = true) : count P ≤ count Q := List.countP_mono_left fun i _ => h i
theorem count_pos : ∀ {n : Nat} {P : Fin n → Bool}, 0 < count P ↔ ∃ i, P i = true
  | 0, _ => ⟨fun h => by simp [count] at h, fun ⟨i, _⟩ => i.elim0⟩
  | n + 1, P => by
    rw [count_succ]; have ih := count_pos (P := fun i => P i.succ)
    constructor
    · intro h; by_cases p : P 0 = true
      · exact ⟨0, p⟩
      · obtain ⟨i, hi⟩ := ih.1 (by simpa [p] using h); exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩; refine Fin.cases (fun h => ?_) (fun i h => ?_) i hi
      · simp [h]; omega
      · have := ih.2 ⟨i, h⟩; omega
theorem count_zero {P : Fin n → Bool} : count P = 0 ↔ ∀ i, P i = false := by
  have := count_pos (P := P); simp only [← Bool.not_eq_true, ← not_exists, ← this]; omega
theorem count_true : ∀ n, count (fun _ : Fin n => true) = n
  | 0 => rfl
  | n + 1 => by rw [count_succ, count_true n]; simp; omega
theorem count_split (P Q : Fin n → Bool) : count P = count (fun i => P i && Q i) + count (fun i => P i && !Q i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count_succ P, count_succ, count_succ, ih (fun i => P i.succ) (fun i => Q i.succ)]; cases P 0 <;> cases Q 0 <;> simp <;> omega
theorem count_not (P : Fin n → Bool) : count P + count (fun i => !P i) = n := by
  have := count_split (fun _ : Fin n => true) P; simpa [count_true] using this.symm
/-- Two groups without a common member. -/
theorem count_disjoint {P Q : Fin n → Bool} (h : ∀ i, P i = true → Q i = false) : count P + count Q ≤ n := by
  have a := count_not P; have b : count Q ≤ count fun i => !P i := count_mono fun i hi => by
    cases p : P i with | false => rfl | true => rw [h i p] at hi; cases hi
  omega
/-- Any number up to the size of a group can be picked from it. -/
theorem exists_sub : ∀ {n : Nat} (P : Fin n → Bool) (k : Nat), k ≤ count P → ∃ Q : Fin n → Bool, (∀ i, Q i = true → P i = true) ∧ count Q = k
  | 0, _, k, h => ⟨fun _ => false, by simp, by simp [count] at h ⊢; omega⟩
  | n + 1, P, k, h => by
    rw [count_succ] at h
    by_cases p : P 0 = true ∧ 0 < k
    · obtain ⟨Q, sub, c⟩ := exists_sub (fun i => P i.succ) (k - 1) (by simp [p.1] at h; omega)
      refine ⟨Fin.cases true Q, fun i => Fin.cases (fun _ => p.1) (fun i => sub i) i, ?_⟩
      rw [count_succ]; show (if true = true then 1 else 0) + count (fun i => Q i) = k; rw [if_pos rfl]; have := p.2
      exact (by omega : ∀ c, c = k - 1 → 1 + c = k) _ c
    · obtain ⟨Q, sub, c⟩ := exists_sub (fun i => P i.succ) k (by by_cases q : P 0 = true <;> simp [q] at h p <;> omega)
      refine ⟨Fin.cases false Q, fun i => Fin.cases (by simp) (fun i => sub i) i, ?_⟩
      rw [count_succ]; show (if false = true then 1 else 0) + count (fun i => Q i) = k; simpa using c

/-- How many machines hold `u` in field `x`. -/
def num {n : Nat} (x : Fin n → Vote) (u : Vote) : Nat := count fun q => x q == u
theorem num_pos {x : Fin n → Vote} {u : Vote} : 0 < num x u ↔ ∃ q, x q = u := by simp [num, count_pos]
theorem num_zero {x : Fin n → Vote} {u : Vote} : num x u = 0 ↔ ∀ q, x q ≠ u := by simp [num, count_zero]
theorem num_le (x : Fin n → Vote) (u : Vote) : num x u ≤ n := count_le _
theorem num_sum (x : Fin n → Vote) : num x (some false) + num x (some true) + num x none = n := by
  have a := count_not fun q => x q == none
  have b := count_split (fun q => !(x q == none)) fun q => x q == some false
  have c : count (fun q => !(x q == none) && x q == some false) = num x (some false) := count_congr fun q => by cases x q with | none => rfl | some v => cases v <;> rfl
  have e : count (fun q => !(x q == none) && !(x q == some false)) = num x (some true) := count_congr fun q => by cases x q with | none => rfl | some v => cases v <;> rfl
  have f : num x none = count fun q => x q == none := rfl
  omega
theorem num_const (u : Vote) : num (fun _ : Fin n => u) u = n := by simp [num, count_true]

/-! ### Rounding up to shares of `d` -/

/-- `d·c/n` rounded up: how many of the shares 0/d, 1/d, ... a group of `c` out of `n` machines exceeds. -/
def slot (d n c : Nat) : Nat := (d * c + n - 1) / n
theorem lt_slot (hn : 0 < n) {k c : Nat} : k < slot d n c ↔ k * n < d * c := by
  rw [slot, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hn, Nat.add_mul]; omega
theorem slot_zero (hn : 0 < n) : slot d n 0 = 0 := by
  have := lt_slot (d := d) hn (k := 0) (c := 0); simp at this; omega
theorem slot_mono {a b : Nat} (h : a ≤ b) : slot d n a ≤ slot d n b :=
  Nat.div_le_div_right (by have := Nat.mul_le_mul_left d h; omega)
theorem slot_pos (hn : 0 < n) (hd : 0 < d) {c : Nat} : 0 < slot d n c ↔ 0 < c := by
  rw [lt_slot hn]; simp [Nat.mul_pos_iff_of_pos_left hd]
theorem slot_all (hn : 0 < n) : slot d n n = d := by
  rcases Nat.lt_trichotomy (slot d n n) d with h | h | h
  · have := mt (lt_slot hn (k := slot d n n) (c := n)).2 (Nat.lt_irrefl _); exact absurd (Nat.mul_lt_mul_of_pos_right h hn) this
  · exact h
  · have := (lt_slot hn).1 h; omega
theorem slot_le (hn : 0 < n) {c : Nat} (h : c ≤ n) : slot d n c ≤ d := Nat.le_trans (slot_mono h) (Nat.le_of_eq (slot_all hn))
/-- Splitting a group never loses a share. -/
theorem slot_add (hn : 0 < n) (a b : Nat) : slot d n (a + b) ≤ slot d n a + slot d n b := by
  refine Nat.le_of_not_lt fun h => ?_
  have := (lt_slot hn).1 h
  have p := mt (lt_slot hn (k := slot d n a) (c := a)).2 (Nat.lt_irrefl _)
  have q := mt (lt_slot hn (k := slot d n b) (c := b)).2 (Nat.lt_irrefl _)
  rw [Nat.add_mul, Nat.mul_add] at this; omega
/-- **Two groups always fit into d + 1 machines.** Three may not, and that is where the published 2d + 1 comes from. -/
theorem two_fit (hn : 0 < n) {a b : Nat} (h : a + b ≤ n) : slot d n a + slot d n b ≤ d + 1 := by
  rcases Nat.eq_zero_or_pos (slot d n a) with ha | ha
  · have := slot_le (d := d) hn (c := b) (by omega); omega
  rcases Nat.eq_zero_or_pos (slot d n b) with hb | hb
  · have := slot_le (d := d) hn (c := a) (by omega); omega
  have p := (lt_slot (d := d) hn (k := slot d n a - 1) (c := a)).1 (by omega)
  have q := (lt_slot (d := d) hn (k := slot d n b - 1) (c := b)).1 (by omega)
  have r : (slot d n a - 1 + (slot d n b - 1)) * n < d * n := by
    have := Nat.mul_le_mul_left d h; rw [Nat.add_mul]; rw [Nat.mul_add] at this; omega
  have := Nat.lt_of_mul_lt_mul_right r; omega
/-- With d + 1 machines, "more than k/d of them" means "at least k + 1". -/
theorem small {k t : Nat} (hk : k < d) : k * (d + 1) < d * t ↔ k < t := by
  constructor
  · intro h; refine Nat.lt_of_not_le fun l => ?_
    have := Nat.mul_le_mul_left d l; rw [Nat.mul_add, Nat.mul_comm k d] at h; omega
  · intro h; have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; rw [Nat.mul_add, Nat.mul_comm k d]; omega

/-! ### What a machine heard, as three numbers -/
structure Tally where
  f : Nat
  t : Nat
  b : Nat
def Tally.votes (r : Tally) : Bool → Nat | false => r.f | true => r.t
@[simp] theorem Tally.votes_false (r : Tally) : r.votes false = r.f := rfl
@[simp] theorem Tally.votes_true (r : Tally) : r.votes true = r.t := rfl
/-- `r` can be heard when field `x` is sent and the network keeps its promise about numbers. -/
def Tally.ok (d n : Nat) (w : Net) (x : Fin n → Vote) (r : Tally) : Prop :=
  r.f ≤ num x (some false) ∧ r.t ≤ num x (some true) ∧ r.b ≤ num x none ∧ ∀ c, w.hear = some c → c * n < d * (r.f + r.t + r.b)

/-- A heard set splits into zeros, ones and blanks. -/
theorem heard_sum (x : Fin n → Vote) (S : Fin n → Bool) : heard x S false + heard x S true + count (fun q => S q && x q == none) = count S := by
  have p := count_split S fun q => x q == none
  have q := count_split (fun q => S q && !(x q == none)) fun q => x q == some false
  have e1 : count (fun q => S q && !(x q == none) && x q == some false) = heard x S false := count_congr fun q => by cases S q <;> cases x q with | none => rfl | some v => cases v <;> rfl
  have e2 : count (fun q => S q && !(x q == none) && !(x q == some false)) = heard x S true := count_congr fun q => by cases S q <;> cases x q with | none => rfl | some v => cases v <;> rfl
  omega
theorem heard_le (x : Fin n → Vote) (S : Fin n → Bool) (v : Bool) : heard x S v ≤ num x (some v) := count_mono fun q => by simp
/-- The numbers that belong to a set of heard machines. -/
def tallyOf (x : Fin n → Vote) (S : Fin n → Bool) : Tally := ⟨heard x S false, heard x S true, count fun q => S q && x q == none⟩
theorem tallyOf_votes (x : Fin n → Vote) (S : Fin n → Bool) : (tallyOf x S).votes = heard x S := funext fun v => by cases v <;> rfl
/-- Any three numbers within reach come from some set of heard machines. -/
theorem hear (x : Fin n → Vote) (r : Tally) (hf : r.f ≤ num x (some false)) (ht : r.t ≤ num x (some true)) (hb : r.b ≤ num x none) :
    ∃ S : Fin n → Bool, heard x S = r.votes ∧ count S = r.f + r.t + r.b := by
  obtain ⟨F, sf, cf⟩ := exists_sub _ _ hf; obtain ⟨T, st, ct⟩ := exists_sub _ _ ht; obtain ⟨B, sb, cb⟩ := exists_sub _ _ hb
  let S : Fin n → Bool := fun q => match x q with | some false => F q | some true => T q | none => B q
  have f : heard x S false = r.f := by
    rw [← cf]; refine count_congr fun q => ?_; have a := sf q; simp only [S]; revert a; cases x q with | none => cases F q <;> simp | some v => cases v <;> cases F q <;> simp
  have t : heard x S true = r.t := by
    rw [← ct]; refine count_congr fun q => ?_; have a := st q; simp only [S]; revert a; cases x q with | none => cases T q <;> simp | some v => cases v <;> cases T q <;> simp
  have b : count (fun q => S q && x q == none) = r.b := by
    rw [← cb]; refine count_congr fun q => ?_; have a := sb q; simp only [S]; revert a; cases x q with | none => cases B q <;> simp | some v => cases v <;> cases B q <;> simp
  exact ⟨S, funext fun v => by cases v; exact f; exact t, by rw [← heard_sum x S, f, t, b]⟩

/-- **A round is a choice of three numbers for every machine**, the same numbers for all if all hear the same machines. -/
theorem round2_iff {w : Net} {G H : Guard} {x y z : Fin n → Vote} : round2 d n w G H x y z ↔
    ∃ r : Fin n → Tally, (∀ p, (r p).ok d n w x) ∧ (w.same = true → ∀ p q, r p = r q) ∧
      ∀ p, G.gives d n (r p).votes (y p) ∧ H.gives d n (r p).votes (z p) := by
  constructor
  · rintro ⟨S, ⟨hh, hs⟩, h⟩
    refine ⟨fun p => tallyOf x (S p), fun p => ⟨heard_le x _ _, heard_le x _ _, count_mono fun q => by simp, fun c hc => ?_⟩, fun s p q => by simp only [hs s p q], fun p => ?_⟩
    · have := hh c hc p; rw [← heard_sum x (S p)] at this; exact this
    · rw [tallyOf_votes]; exact h p
  · rintro ⟨r, ok, hs, h⟩
    have key : ∀ t : Tally, ∃ S : Fin n → Bool, t.ok d n w x → heard x S = t.votes ∧ count S = t.f + t.t + t.b := fun t => by
      by_cases o : t.ok d n w x
      · obtain ⟨S, hS⟩ := hear x t o.1 o.2.1 o.2.2.1; exact ⟨S, fun _ => hS⟩
      · exact ⟨fun _ => false, fun o' => absurd o' o⟩
    obtain ⟨F, hF⟩ := Classical.axiomOfChoice key
    refine ⟨fun p => F (r p), ⟨fun c hc p => ?_, fun s p q => by simp only [hs s p q]⟩, fun p => ?_⟩
    · rw [(hF _ (ok p)).2]; exact (ok p).2.2.2 c hc
    · rw [(hF _ (ok p)).1]; exact h p
/-- One field is the special case where the same field is filled twice. -/
theorem round_iff {w : Net} {G : Guard} {x y : Fin n → Vote} : round d n w G x y ↔ round2 d n w G G x y y := by
  constructor
  · rintro ⟨S, ok, h⟩; exact ⟨S, ok, fun p => ⟨h p, h p⟩⟩
  · rintro ⟨S, ok, h⟩; exact ⟨S, ok, fun p => (h p).1⟩
/-- A guard always gives something, if only nothing. -/
theorem Guard.total (d n : Nat) (G : Guard) (h : Bool → Nat) : ∃ u, G.gives d n h u := by
  by_cases e : ∃ v, G.allows d n h v
  · obtain ⟨v, hv⟩ := e; exact ⟨some v, hv⟩
  · exact ⟨none, fun v hv => e ⟨v, hv⟩⟩
end Machines
