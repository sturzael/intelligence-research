import Coins
/-! How the small inputs keep up with the large ones, in general. `K y y'` says: if the large machines write `y` as their new inputs and the small ones `y'`, then the new small inputs represent the new large ones.
What the proof for a whole phase needs of `K` is collected in `Keeper`. It holds for inputs that keep their old value where nothing is written, for free coins (a special case, see CCutoff.lean) and for a lucky toss. -/
namespace Machines
variable {n d : Nat}

structure Keeper (n d : Nat) (K : (Fin n → Vote) → (Fin (d + 1) → Vote) → Prop) : Prop where
  /-- If nobody writes anything, the small system writes nothing either. -/
  blank : K (fun _ => none) fun _ => none
  /-- If at most one value is written, the small machines can copy large ones so that any group `A` gets its share, and a chosen member of it is copied. -/
  single : ∀ y, Single y → ∀ (A : Fin n → Bool) q, A q = true → ∃ m : Fin (d + 1) → Fin n, K y (fun j => y (m j)) ∧ slot d n (count A) ≤ count (fun j => A (m j)) ∧ (∃ j, m j = q) ∧
    (((∃ r, A r = true ∧ y r = none) ∨ ∀ r, y r ≠ none) → A (m 0) = true)
  /-- If some write `v` and the others nothing, both kinds can be present. -/
  two : ∀ y v, (∀ q, y q ≠ some (!v)) → ∀ p q, y p = some v → y q = none → ∃ m : Fin (d + 1) → Fin n, K y (fun j => y (m j)) ∧ (∃ j, y (m j) = some v) ∧ ∃ j, y (m j) = none
  /-- If both values are written, the small machines can copy large ones so that those who do not write `w` get their share, machine 0 among them. -/
  mixed : ∀ y, Mixed y → ∀ w, ∃ m : Fin (d + 1) → Fin n, K y (fun j => y (m j)) ∧ slot d n (count fun q => y q != some w) ≤ count (fun j => y (m j) != some w) ∧ y (m 0) ≠ some w
  /-- If all small machines may write what they like, they can write both values, each with its share, and nobody is blank. -/
  filled : ∀ y, ∃ y' : Fin (d + 1) → Vote, K y y' ∧ Filled y' ∧ Mixed y' ∧ ∀ v, slot d n (num y (some v)) ≤ num y' (some v)

/-- Somebody can always be copied. -/
theorem Keeper.any {K : (Fin n → Vote) → (Fin (d + 1) → Vote) → Prop} (kp : Keeper n d K) (hn : 0 < n) (y : Fin n → Vote) : ∃ m : Fin (d + 1) → Fin n, K y fun j => y (m j) := by
  rcases mixed_or_single y with m | s
  · obtain ⟨m, k, -⟩ := kp.mixed y m true; exact ⟨m, k⟩
  · obtain ⟨m, k, -⟩ := kp.single y s (fun _ => true) ⟨0, hn⟩ rfl; exact ⟨m, k⟩

/-- **Old inputs stay where nothing is written.** -/
theorem keeps_keeper {stamped : Bool} {t : Nat} {x : Fin n → Bool} {τ : Fin n → Nat} {x' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat}
    (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) : Keeper n d (Keeps d stamped t x τ x' τ') where
  blank := keeps_blank rep
  single y _ A q hq := keep_sample hd hn rep old old' y A q hq
  two _ _ one _ _ hp hq := keep_two hd hn rep old old' one hp hq
  mixed y my w := by
    obtain ⟨q, hq⟩ := my (!w)
    obtain ⟨m, k, share, -, zero⟩ := keep_sample hd hn rep old old' y (fun q => y q != some w) q (by simp only [hq]; cases w <;> rfl)
    refine ⟨m, k, share, bne_iff_ne.1 (zero ?_)⟩
    exact (Classical.exists_or_forall_not fun r => y r = none).imp_left fun ⟨r, hr⟩ => ⟨r, by simp [hr], hr⟩
  filled y := keep_filled hd hn old old' y

/-! ### A lucky toss -/

/-- The bit that all machines draw that write nothing, by the rule `lt`. -/
def draw (lt : Nat → Nat → Bool) (d n : Nat) (i : Fin n → Vote) : Bool := lt (slot d n (num i (some false))) (slot d n (num i (some true)))
/-- After a lucky toss in both systems the small inputs represent the large ones. -/
def Tossed (lt : Nat → Nat → Bool) (y : Fin n → Vote) (y' : Fin (d + 1) → Vote) : Prop :=
  Fits (full (next (fun _ => draw lt d n y) y)) (full (next (fun _ => draw lt d (d + 1) y') y'))
variable {lt : Nat → Nat → Bool} {y : Fin n → Vote} {y' : Fin (d + 1) → Vote}

theorem slot_self {c : Nat} (h : c ≤ d) : slot d (d + 1) c = c := by
  refine Nat.le_antisymm (Nat.le_of_not_lt fun l => ?_) (Nat.le_of_not_lt fun l => ?_)
  · have := (lt_slot (Nat.succ_pos d)).1 l
    rw [Nat.mul_succ, Nat.mul_comm] at this
    omega
  · have : ¬ slot d (d + 1) c < slot d (d + 1) c := Nat.lt_irrefl _
    exact this ((lt_slot (Nat.succ_pos d)).2 ((small (Nat.lt_of_lt_of_le l h)).2 l))
/-- How many have the input `b` or `!b` if the blanks get `b`. -/
theorem num_next {m : Nat} (b : Bool) (y : Fin m → Vote) : num (full (next (fun _ => b) y)) (some (!b)) = num y (some (!b)) ∧ num (full (next (fun _ => b) y)) (some b) + num y (some (!b)) = m := by
  have e : num (full (next (fun _ => b) y)) (some (!b)) = num y (some (!b)) := count_congr fun q => by
    simp only [full, next]; rcases y q with _ | v
    · cases b <;> rfl
    · rfl
  have s := num_sum (full (next (fun _ => b) y)); rw [num_full_none] at s
  refine ⟨e, ?_⟩; rw [← e]; cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega
/-- If the small system writes exactly the share of each value, it draws the same bit. -/
theorem tossed_exact (hn : 0 < n) (h : ∀ v, num y' (some v) = slot d n (num y (some v))) : Tossed lt y y' := by
  have le : ∀ v, slot d n (num y (some v)) ≤ d := fun v => slot_le hn (num_le _ _)
  have same : draw lt d (d + 1) y' = draw lt d n y := by simp only [draw, h, slot_self (le _)]
  unfold Tossed; rw [same]
  have l := num_next (draw lt d n y) y; have s := num_next (draw lt d n y) y'
  refine fits_full hn ((Bool.forall_bool' (draw lt d n y)).2 ⟨?_, ?_⟩)
  · have := two_fit (d := d) hn (Nat.le_of_eq l.2); have := h (!draw lt d n y); omega
  · rw [l.1, s.1, h]; exact Nat.le_refl _
/-- If nobody in the small system is blank, its coins do not matter. -/
theorem tossed_filled (hn : 0 < n) (f : Filled y') (h : ∀ v, slot d n (num (full (next (fun _ => draw lt d n y) y)) (some v)) ≤ num y' (some v)) : Tossed lt y y' := by
  have e : ∀ c, full (next c y') = y' := fun c => funext fun j => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (f j); simp [full, next, hv]
  exact fits_full hn fun v => by rw [e]; exact h v
/-- One blank machine `r` and one writer `w` are copied. -/
theorem tossed_split (hn : 0 < n) {b : Bool} (one : ∀ q, y q ≠ some (!b)) {r w : Fin n} (hr : y r = none) (hw : y w = some b ∨ num y (some b) = 0) :
    ∃ m : Fin (d + 1) → Fin n, Tossed lt y (fun j => y (m j)) ∧ m 0 = r ∧
      ∀ P : Fin n → Bool, count (fun j => P (m j)) = (if P r then d + 1 - slot d n (num y (some b)) else 0) + if P w then slot d n (num y (some b)) else 0 := by
  obtain ⟨m, m0, c⟩ := exists_split r w (slot_le (d := d) hn (num_le y (some b)))
  refine ⟨m, tossed_exact hn ((Bool.forall_bool' b).2 ⟨?_, ?_⟩), m0, c⟩
  · refine (c fun q => y q == some b).trans ?_
    rcases hw with h | h
    · simp [hr, h]
    · simp [hr, h, slot_zero hn]
  · rw [num_zero.2 one, slot_zero hn]; exact num_zero.2 fun j => one _

/-- **With a lucky toss.** Only one thing is different: if both values are written and some machines write nothing, the numbers of writers have to be matched exactly. -/
theorem tossed_keeper (hd : 0 < d) (hn : 0 < n) (lt : Nat → Nat → Bool) : Keeper n d (Tossed lt) where
  blank := tossed_exact hn fun v => by
    have : ∀ m, num (fun _ : Fin m => (none : Vote)) (some v) = 0 := fun m => num_zero.2 fun _ e => nomatch e
    rw [this, this, slot_zero hn]
  single y s A q hq := by
    obtain ⟨b, one⟩ : ∃ b, ∀ q, y q ≠ some (!b) := by obtain ⟨v, hv⟩ := s; exact ⟨!v, by simpa using hv⟩
    by_cases f : ∀ r, y r ≠ none
    · -- All write `b`.
      have all : ∀ r, y r = some b := fun r => (value_or_blank (one r)).resolve_right (f r)
      refine ⟨fun _ => q, tossed_filled hn (fun _ => f q) ((Bool.forall_bool' b).2 ⟨?_, ?_⟩), ?_, ⟨0, rfl⟩, fun _ => hq⟩
      · simp only [all q]; rw [num_const]; exact Nat.le_succ_of_le (slot_le hn (num_le _ _))
      · rw [num_zero.2 fun r => by simp [full, next, all r], slot_zero hn]; exact Nat.zero_le _
      · simp only [hq, count_true]; exact Nat.le_succ_of_le (slot_le hn (count_le _))
    obtain ⟨r₁, h₁⟩ : ∃ r, y r = none := by simpa using f
    -- Whom to copy: members of `A` where possible, and `q` itself.
    obtain ⟨r, hr, r1, r2⟩ : ∃ r, y r = none ∧ ((∃ r, A r = true ∧ y r = none) → A r = true) ∧ (y q = none → r = q) := by
      by_cases e : y q = none
      · exact ⟨q, e, fun _ => hq, fun _ => rfl⟩
      · by_cases h : ∃ r, A r = true ∧ y r = none
        · obtain ⟨r, a, h⟩ := h; exact ⟨r, h, fun _ => a, fun h => absurd h e⟩
        · exact ⟨r₁, h₁, fun h' => absurd h' h, fun h => absurd h e⟩
    obtain ⟨w, hw, w1, w2⟩ : ∃ w, (y w = some b ∨ num y (some b) = 0) ∧ ((∃ r, A r = true ∧ y r = some b) → A w = true) ∧ (y q = some b → w = q) := by
      by_cases e : y q = some b
      · exact ⟨q, .inl e, fun _ => hq, fun _ => rfl⟩
      · by_cases h : ∃ r, A r = true ∧ y r = some b
        · obtain ⟨r, a, h⟩ := h; exact ⟨r, .inl h, fun _ => a, fun h => absurd h e⟩
        · by_cases h' : ∃ w, y w = some b
          · obtain ⟨w, hw⟩ := h'; exact ⟨w, .inl hw, fun h' => absurd h' h, fun h => absurd h e⟩
          · exact ⟨q, .inr (num_zero.2 (not_exists.1 h')), fun h' => absurd h' h, fun h => absurd h e⟩
    obtain ⟨m, k, m0, c⟩ := tossed_split (d := d) (lt := lt) hn one hr hw
    have le := slot_le (d := d) hn (num_le y (some b))
    refine ⟨m, k, ?_, ?_, fun h => ?_⟩
    · rw [c]
      by_cases a : A r = true
      · by_cases a' : A w = true
        · rw [if_pos a, if_pos a']; have := slot_le (d := d) hn (count_le A); omega
        · have := share_fit (d := d) hn (y := y) (w := !b) (A := A) fun p hp e => a' (w1 ⟨p, hp, by simpa using e⟩)
          rw [Bool.not_not] at this; rw [if_pos a]; omega
      · have none' : ∀ p, A p = true → y p = some b := fun p hp => (value_or_blank (one p)).resolve_right fun e => a (r1 ⟨p, hp, e⟩)
        have : slot d n (count A) ≤ slot d n (num y (some b)) := slot_mono (count_mono fun p hp => by simp [none' p hp])
        rw [if_pos (w1 ⟨q, hq, none' q hq⟩)]; omega
    · rcases value_or_blank (one q) with e | e
      · have pos : 0 < slot d n (num y (some b)) := (slot_pos hn hd).2 (num_pos.2 ⟨q, e⟩)
        have := c fun p => p == q
        rw [w2 e, if_pos (show (q == q) = true by simp)] at this
        obtain ⟨j, hj⟩ := count_pos.1 (show 0 < count fun j => m j == q by omega); exact ⟨j, beq_iff_eq.1 hj⟩
      · exact ⟨0, m0.trans (r2 e)⟩
    · rw [m0]; exact r1 (h.resolve_right fun h => h _ h₁)
  two y v one p q hp hq := by
    obtain ⟨m, k, m0, c⟩ := tossed_split (d := d) (lt := lt) hn one hq (.inl hp)
    have pos : 0 < slot d n (num y (some v)) := (slot_pos hn hd).2 (num_pos.2 ⟨p, hp⟩)
    have := c fun r => y r == some v
    rw [if_pos (show (y p == some v) = true by simp [hp])] at this
    obtain ⟨j, hj⟩ := count_pos.1 (show 0 < count fun j => y (m j) == some v by omega)
    exact ⟨m, k, ⟨j, beq_iff_eq.1 hj⟩, 0, by rw [m0, hq]⟩
  mixed y my w := by
    obtain ⟨p, hp⟩ := my w; obtain ⟨q, hq⟩ := my (!w)
    have room : slot d n (num y (some w)) + slot d n (num y (some (!w))) ≤ d + 1 := two_fit hn (count_disjoint fun r hr => by rw [beq_iff_eq.1 hr]; cases w <;> rfl)
    obtain ⟨r, hr⟩ : ∃ r, y r = none ∨ ((∀ r, y r ≠ none) ∧ r = q) := by
      by_cases e : ∃ r, y r = none
      · obtain ⟨r, h⟩ := e; exact ⟨r, .inl h⟩
      · exact ⟨q, .inr ⟨not_exists.1 e, rfl⟩⟩
    have yr : y r ≠ some w := by rcases hr with h | ⟨-, rfl⟩ <;> rw [‹y r = _›] <;> cases w <;> nofun
    have yq : y q ≠ some w := by rw [hq]; cases w <;> nofun
    have le := slot_le (d := d) hn (num_le y (some w))
    obtain ⟨m, c₁⟩ := exists_three p q r (Nat.le_add_right (slot d n (num y (some w))) (slot d n (num y (some (!w))))) room
    have other : count (fun j => y (m j) != some w) = d + 1 - slot d n (num y (some w)) := by
      rw [c₁ fun r => y r != some w]; simp [hp, yq, yr]; omega
    obtain ⟨j₀, h₀⟩ := count_pos.1 (show 0 < count fun j => y (m j) != some w by omega)
    -- Machine 0 changes places with one that does not write `w`.
    have c : ∀ P : Fin n → Bool, count (fun j => P (m (if j = 0 then j₀ else if j = j₀ then 0 else j))) = count fun j => P (m j) := fun P => count_swap 0 j₀ fun j => P (m j)
    have nw : num (fun j => y (m (if j = 0 then j₀ else if j = j₀ then 0 else j))) (some w) = slot d n (num y (some w)) := by
      refine (c fun r => y r == some w).trans ?_; rw [c₁ fun r => y r == some w]; simp [hp, yq, yr]
    refine ⟨fun j => m (if j = 0 then j₀ else if j = j₀ then 0 else j), ?_, ?_, ?_⟩
    rotate_left
    · rw [c fun r => y r != some w, other]
      have := two_fit (d := d) hn (count_disjoint (P := fun r => y r != some w) (Q := fun r => y r == some w) fun r hr => by simpa using hr)
      have : slot d n (count fun r => y r == some w) = slot d n (num y (some w)) := rfl
      omega
    · simpa using h₀
    · rcases hr with hr | ⟨f, rfl⟩
      · refine tossed_exact hn ((Bool.forall_bool' w).2 ⟨nw, ?_⟩)
        refine (c fun r => y r == some (!w)).trans ?_; rw [c₁ fun r => y r == some (!w)]
        have : (some w == some (!w)) = false := by cases w <;> rfl
        simp [hp, hq, hr, this]
      · have e : ∀ c, full (next c y) = y := fun c => funext fun j => by obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (f j); simp [full, next, hv]
        refine tossed_filled hn (fun _ => f _) ((Bool.forall_bool' w).2 ⟨by rw [e, nw]; exact Nat.le_refl _, ?_⟩)
        rw [e]; refine Nat.le_trans ?_ (Nat.le_of_eq (c fun r => y r == some (!w)).symm)
        rw [c₁ fun r => y r == some (!w)]
        have : (some w == some (!w)) = false := by cases w <;> rfl
        simp [hp, hq, this]
  filled y := by
    obtain ⟨y', k, f, mx, share⟩ := keep_filled (stamped := false) (t := 0) (x := fun _ => draw lt d n y) (τ := fun _ => 0) (x' := fun _ => false) (τ' := fun _ => 0) hd hn (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0) y
    have e : full (next (fun _ => false) y') = y' := funext fun j => by obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (f j); simp [full, next, hv]
    exact ⟨y', tossed_filled hn f fun v => by have := k (some v); rwa [e] at this, f, mx, share⟩
end Machines
