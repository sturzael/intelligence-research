import LHold
/-! How the small inputs keep up with the large ones. Pure counting and times, no voting. For inputs without timestamps this is known from Keep.lean and Sample.lean. -/
namespace Machines
variable {n d : Nat} {stamped : Bool} {t : Nat} {x : Fin n → Bool} {τ : Fin n → Nat} {x' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat} {y : Fin n → Vote}

/-! ### With timestamps: groups and their latest values after a phase -/

section
variable {m : Nat} {a : Fin m → Bool} {σ : Fin m → Nat} {i : Fin m → Vote} {S : Fin m → Bool} {v w : Bool}

/-- If a member of the group wrote `w`, this is the latest value, unless `w` is 1 and another member wrote 0. -/
theorem latest_written (old : ∀ p, σ p ≤ t) {q : Fin m} (hq : S q = true) (e : i q = some w) (h : w = true → ∀ r, S r = true → i r ≠ some false) : Latest (next a i) (stamp t σ i) S w := by
  refine ⟨q, hq, by simp [next, e], fun r hr => ?_⟩
  rcases e' : i r with _ | u
  · left; have := old r; simp [stamp, e, e']; omega
  · right; refine ⟨by simp [stamp, e, e'], ?_⟩
    cases w
    · exact .inl rfl
    · right; cases u
      · exact absurd e' (h rfl r hr)
      · simp [next, e']
/-- Where nothing is written, the latest value stays. -/
theorem latest_same (h : ∀ r, S r = true → i r = none) : Latest (next a i) (stamp t σ i) S w ↔ Latest a σ S w := by
  have e : ∀ r, S r = true → next a i r = a r ∧ stamp t σ i r = σ r := fun r hr => by simp [next, stamp, h r hr]
  constructor
  · rintro ⟨q, hq, e', top⟩
    refine ⟨q, hq, (e q hq).1 ▸ e', fun r hr => ?_⟩; have := top r hr; rwa [(e r hr).1, (e r hr).2, (e q hq).2] at this
  · rintro ⟨q, hq, e', top⟩
    refine ⟨q, hq, (e q hq).1.trans e', fun r hr => ?_⟩; rw [(e r hr).1, (e r hr).2, (e q hq).2]; exact top r hr
/-- If anybody in the group wrote something, somebody wrote the latest value. If somebody wrote 0, that is it. -/
theorem written_latest (old : ∀ p, σ p ≤ t) (h : Latest (next a i) (stamp t σ i) S w) {r : Fin m} (hr : S r = true) {u : Bool} (e : i r = some u) :
    (∃ q, S q = true ∧ i q = some w) ∧ (u = false → w = false) := by
  obtain ⟨q, hq, e', top⟩ := h
  have hq' : ∃ u', i q = some u' := Option.ne_none_iff_exists'.1 fun n => by
    have b := old q; have := top r hr; rw [show stamp t σ i q = σ q from if_pos n, show stamp t σ i r = t + 1 from if_neg (by rw [e]; nofun)] at this; omega
  obtain ⟨u', hu⟩ := hq'
  obtain rfl : u' = w := by simpa [next, hu] using e'
  refine ⟨⟨q, hq, hu⟩, fun h0 => ?_⟩
  subst h0
  have := top r hr; simpa [stamp, next, e, hu] using this
end

theorem rep_stamped : Rep d true x τ x' τ' ↔ ∀ w S, Latest x τ S w → ∃ S', Latest x' τ' S' w ∧ slot d n (count S) ≤ count S' := by simp [Rep]
/-- A group of `d` small machines is big enough for everything. -/
theorem enough_d (hn : 0 < n) {S' : Fin (d + 1) → Bool} (h : d ≤ count S') (S : Fin n → Bool) : slot d n (count S) ≤ count S' := Nat.le_trans (slot_le hn (count_le S)) h
theorem all_but (j : Fin (d + 1)) : count (fun i => !(i == j)) = d := by have := count_not fun i => i == j; rw [count_eq] at this; omega

/-- Among the groups with some property there is a largest one. -/
theorem exists_largest {n : Nat} {C : (Fin n → Bool) → Prop} : ∀ (k : Nat) (S : Fin n → Bool), C S → n ≤ count S + k → ∃ S₀, C S₀ ∧ ∀ S, C S → count S ≤ count S₀
  | 0, S, h, e => ⟨S, h, fun S' _ => Nat.le_trans (count_le S') e⟩
  | k + 1, S, h, e => by
    by_cases b : ∃ S', C S' ∧ count S < count S'
    · obtain ⟨S', h', l⟩ := b; exact exists_largest k S' h' (by omega)
    · exact ⟨S, h, fun S' h' => Nat.le_of_not_lt fun l => b ⟨S', h', l⟩⟩
/-- If only `v` is written, the groups with the latest value `!v` are old ones, and nobody in them writes anything. Either there is none, or a small group `T` can stand for the largest one, `S₀`. -/
theorem stamped_old (hd : 0 < d) (hn : 0 < n) (rep : Rep d true x τ x' τ') (old : ∀ p, τ p ≤ t) {v : Bool} (one : ∀ q, y q ≠ some (!v)) :
    (∀ S, ¬ Latest (next x y) (stamp t τ y) S (!v)) ∨ ∃ (T : Fin (d + 1) → Bool) (S₀ : Fin n → Bool), (∃ r, S₀ r = true) ∧ (∀ r, S₀ r = true → y r = none) ∧ Latest x' τ' T (!v) ∧ count T = slot d n (count S₀) ∧
      ∀ S, Latest (next x y) (stamp t τ y) S (!v) → slot d n (count S) ≤ count T := by
  have silent : ∀ S, Latest (next x y) (stamp t τ y) S (!v) → ∀ r, S r = true → y r = none := fun S h r hr => Option.eq_none_iff_forall_ne_some.2 fun u e => by
    obtain ⟨⟨q, -, hq⟩, -⟩ := written_latest old h hr e; exact one q hq
  by_cases h : ∃ S, Latest (next x y) (stamp t τ y) S (!v)
  case neg => exact .inl (not_exists.1 h)
  obtain ⟨S, h⟩ := h
  obtain ⟨S₀, h₀, top⟩ := exists_largest (C := fun S => Latest (next x y) (stamp t τ y) S (!v)) n S h (Nat.le_add_left ..)
  have ⟨r, hr, _⟩ := h₀
  obtain ⟨T₀, ⟨q, hq, e, best⟩, big⟩ := rep_stamped.1 rep _ _ ((latest_same (silent S₀ h₀)).1 h₀)
  have pos := (slot_pos (d := d) hn hd).2 (count_pos.2 ⟨r, hr⟩)
  obtain ⟨T, size, qT, sub⟩ := exists_between (P := fun j => j == q) (fun j hj => by simp at hj; exact hj ▸ hq) (by rw [count_eq]; omega) big
  exact .inr ⟨T, S₀, ⟨r, hr⟩, silent S₀ h₀, ⟨q, qT q (by simp), e, fun j hj => best j (sub j hj)⟩, size, fun S h => size ▸ slot_mono (top S h)⟩
/-- Then `T` can copy a machine that writes nothing and all others one that writes `v`. -/
theorem stamped_split (hn : 0 < n) (old' : ∀ j, τ' j ≤ t) {v : Bool} {q r : Fin n} (hq : y q = some v) (hr : y r = none) {T : Fin (d + 1) → Bool} (hT : Latest x' τ' T (!v)) (few : count T ≤ d)
    (big : ∀ S, Latest (next x y) (stamp t τ y) S (!v) → slot d n (count S) ≤ count T) : Keeps d true t x τ x' τ' y (fun j => y (if T j then r else q)) ∧ ∃ j, T j = false := by
  have out : ∃ j, T j = false := Classical.byContradiction fun h => by
    have : ∀ j, T j = true := fun j => by cases e : T j; exact absurd ⟨j, e⟩ h; rfl
    rw [count_congr this, count_true] at few; omega
  refine ⟨rep_stamped.2 fun w S h => ?_, out⟩
  by_cases e : w = v
  · subst e; obtain ⟨j, hj⟩ := out
    refine ⟨fun _ => true, latest_written old' (q := j) rfl (by simp [hj, hq]) fun e k _ => ?_, enough_d hn (by rw [count_true]; omega) S⟩
    subst e; cases T k <;> simp [hq, hr]
  · obtain rfl : w = !v := Bool.eq_not.2 e
    exact ⟨T, (latest_same fun j hj => by simp [hj, hr]).2 hT, big S h⟩
/-- If somebody writes nothing, all small machines but one can copy it, machine 0 among them. The last machine is used to keep both values alive. -/
theorem stamped_blank (hd : 0 < d) (hn : 0 < n) (rep : Rep d true x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) {q : Fin n} (hq : y q = none) :
    ∃ m : Fin (d + 1) → Fin n, Keeps d true t x τ x' τ' y (fun j => y (m j)) ∧ ∀ j, j ≠ Fin.last d → m j = q := by
  have l0 : (0 : Fin (d + 1)) ≠ Fin.last d := Fin.ne_of_val_ne (Nat.ne_of_lt hd)
  obtain ⟨e, he⟩ := latest_exists x' τ' (S := fun j => !(j == Fin.last d)) (q := 0) (by simpa using l0)
  have size := all_but (Fin.last d)
  by_cases w : ∃ p, y p = some (!e)
  · obtain ⟨p, hp⟩ := w
    refine ⟨fun j => if j = Fin.last d then p else q, rep_stamped.2 fun w S h => ?_, fun j hj => if_neg hj⟩
    by_cases c : w = e
    · subst c; exact ⟨_, (latest_same fun j hj => by simp at hj; simp [hj, hq]).2 he, enough_d hn (Nat.le_of_eq size.symm) S⟩
    · obtain rfl : w = !e := Bool.eq_not.2 c
      refine ⟨fun _ => true, latest_written old' (q := Fin.last d) rfl (by simp [hp]) fun c k _ => ?_, enough_d hn (by rw [count_true]; omega) S⟩
      by_cases h : k = Fin.last d <;> simp [h, hp, hq, c]
  · refine ⟨fun _ => q, rep_stamped.2 fun w S h => ?_, fun _ _ => rfl⟩
    have same : ∀ {T w}, Latest (next x' fun _ => y q) (stamp t τ' fun _ => y q) T w ↔ Latest x' τ' T w := fun {T w} => latest_same fun _ _ => hq
    by_cases c : w = e
    · subst c; exact ⟨_, same.2 he, enough_d hn (Nat.le_of_eq size.symm) S⟩
    · obtain rfl : w = !e := Bool.eq_not.2 c
      have := (latest_same fun r hr => Option.eq_none_iff_forall_ne_some.2 fun u e' => by obtain ⟨⟨p, -, hp⟩, -⟩ := written_latest old h hr e'; exact w ⟨p, hp⟩).1 h
      obtain ⟨S', h', b⟩ := rep_stamped.1 rep _ _ this
      exact ⟨S', same.2 h', b⟩

/-- The timestamp version of `sample_keep`. -/
theorem stamped_keep (hd : 0 < d) (hn : 0 < n) (rep : Rep d true x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (y : Fin n → Vote) (A : Fin n → Bool) (q : Fin n) (hq : A q = true) :
    ∃ m : Fin (d + 1) → Fin n, Keeps d true t x τ x' τ' y (fun j => y (m j)) ∧ slot d n (count A) ≤ count (fun j => A (m j)) ∧ (∃ j, m j = q) ∧
      (((∃ r, A r = true ∧ y r = none) ∨ ∀ r, y r ≠ none) → A (m 0) = true) := by
  have l0 : (0 : Fin (d + 1)) ≠ Fin.last d := Fin.ne_of_val_ne (Nat.ne_of_lt hd)
  -- If all but the last machine copy members of `A`, these are enough.
  have most : ∀ {m : Fin (d + 1) → Fin n}, (∀ j, j ≠ Fin.last d → A (m j) = true) → slot d n (count A) ≤ count fun j => A (m j) := fun {m} h =>
    enough_d hn (Nat.le_trans (Nat.le_of_eq (all_but (Fin.last d)).symm) (count_mono fun j hj => h j (by simpa using hj))) A
  rcases hy : y q with _ | v
  · obtain ⟨m, k, h⟩ := stamped_blank hd hn rep old old' hy
    exact ⟨m, k, most fun j hj => by rw [h j hj]; exact hq, ⟨0, h 0 l0⟩, fun _ => by rw [h 0 l0]; exact hq⟩
  by_cases other : ∃ p, y p = some (!v)
  · obtain ⟨p, hp⟩ := other
    cases v with
    | true =>
      refine ⟨fun j => if j = Fin.last d then p else q, rep_stamped.2 fun w S _ => ?_, most fun j hj => by simp [hj, hq], ⟨0, if_neg l0⟩, fun _ => by simp [l0, hq]⟩
      cases w with
      | true =>
        refine ⟨fun j => !(j == Fin.last d), latest_written old' (q := 0) (by simpa using l0) (by simp [l0, hy]) fun _ j hj => ?_, enough_d hn (Nat.le_of_eq (all_but _).symm) S⟩
        simp at hj; simp [hj, hy]
      | false => exact ⟨fun _ => true, latest_written old' (q := Fin.last d) rfl (by simpa using hp) nofun, enough_d hn (by rw [count_true]; omega) S⟩
    | false =>
      have hp : y p = some true := hp
      by_cases h : ∃ r, A r = true ∧ y r ≠ some false
      · obtain ⟨r, hr, yr⟩ := h
        refine ⟨fun j => if j = 0 then q else if j = Fin.last d then p else r, rep_stamped.2 fun w S _ => ?_, most fun j hj => ?_, ⟨0, if_pos rfl⟩, fun _ => by simp [hq]⟩
        · cases w with
          | true =>
            refine ⟨fun j => !(j == 0), latest_written old' (q := Fin.last d) (by simpa using l0.symm) (by simp [l0.symm, hp]) fun _ j hj => ?_, enough_d hn (Nat.le_of_eq (all_but _).symm) S⟩
            simp at hj; by_cases e : j = Fin.last d
            · simp [e, l0.symm, hp]
            · simp [hj, e, yr]
          | false => exact ⟨fun _ => true, latest_written old' (q := 0) rfl (by simpa using hy) nofun, enough_d hn (by rw [count_true]; omega) S⟩
        · by_cases e : j = 0 <;> simp [e, hj, hq, hr]
      · -- All of `A` write 0. Those who write no 0 get their share, by machines that write 1, and the rest is for `A`.
        have B : ∀ r, A r = true → y r = some false := fun r hr => Classical.byContradiction fun e => h ⟨r, hr, e⟩
        have room := two_fit (d := d) hn (count_disjoint (P := A) (Q := fun r => !(y r == some false)) fun r hr => by simp [B r hr])
        have pos := (slot_pos (d := d) hn hd).2 (count_pos (P := fun r => !(y r == some false)).2 ⟨p, by simp [hp]⟩)
        obtain ⟨m, m0, c⟩ := exists_split q p (slot_le (d := d) hn (count_le fun r => !(y r == some false)))
        refine ⟨m, rep_stamped.2 fun w S h => ?_, by rw [c A, if_pos hq]; omega, ⟨0, m0⟩, fun _ => m0 ▸ hq⟩
        cases w with
        | false => exact ⟨fun _ => true, latest_written old' (q := 0) rfl (by rw [m0]; exact hy) nofun, enough_d hn (by rw [count_true]; omega) S⟩
        | true =>
          have size : count (fun j => y (m j) == some true) = slot d n (count fun r => !(y r == some false)) := by rw [c fun r => y r == some true]; simp [hy, hp]
          obtain ⟨j, hj⟩ := count_pos.1 (size ▸ pos)
          refine ⟨fun j => y (m j) == some true, latest_written old' hj (beq_iff_eq.1 hj) fun _ r hr => by rw [beq_iff_eq.1 hr]; nofun,
            Nat.le_trans (slot_mono (count_mono fun r hr => ?_)) (Nat.le_of_eq size.symm)⟩
          simp; intro e; have := (written_latest old h hr e).2 rfl; cases this
  -- Only `v` is written.
  have one : ∀ r, y r ≠ some (!v) := not_exists.1 other
  rcases stamped_old hd hn rep old one with no | ⟨T, S₀, ⟨r₀, h₀⟩, silent, hT, size, big⟩
  · refine ⟨fun _ => q, rep_stamped.2 fun w S h => ?_, by simp only [hq, count_true]; exact Nat.le_succ_of_le (slot_le hn (count_le A)), ⟨0, rfl⟩, fun _ => hq⟩
    by_cases e : w = v
    · subst e; exact ⟨fun _ => true, latest_written old' (q := 0) rfl hy fun e _ _ => by rw [hy, e]; nofun, enough_d hn (by rw [count_true]; omega) S⟩
    · rw [Bool.eq_not.2 e] at h; exact absurd h (no S)
  have few : count T ≤ d := by
    have := two_fit (d := d) hn (count_disjoint (P := S₀) (Q := fun r => r == q) fun r hr => by simp; intro e; rw [e] at hr; rw [silent q hr] at hy; cases hy)
    have := (slot_pos (d := d) hn hd).2 (count_pos (P := fun r => r == q).2 ⟨q, by simp⟩); omega
  by_cases h : ∃ r, A r = true ∧ y r = none
  · obtain ⟨r, hr, yr⟩ := h
    obtain ⟨k, j, hj⟩ := stamped_split (x := x) (τ := τ) hn old' hy yr hT few big
    have all : ∀ j, A (if T j then r else q) = true := fun j => by cases T j <;> simp [hq, hr]
    exact ⟨_, k, by rw [count_congr all, count_true]; exact Nat.le_succ_of_le (slot_le hn (count_le A)), ⟨j, by simp [hj]⟩, fun _ => all 0⟩
  · obtain ⟨k, j, hj⟩ := stamped_split (x := x) (τ := τ) hn old' hy (silent r₀ h₀) hT few big
    refine ⟨_, k, ?_, ⟨j, by simp [hj]⟩, fun c => absurd (silent r₀ h₀) ((c.resolve_left h) r₀)⟩
    have room := two_fit (d := d) hn (count_disjoint (P := S₀) (Q := A) fun r hr => Bool.eq_false_iff.2 fun e => h ⟨r, e, silent r hr⟩)
    have c := count_not T
    exact Nat.le_trans (by omega) (count_mono (P := fun j => !T j) fun j hj => by simp at hj; simp [hj, hq])
/-- The timestamp version of `good_copy_two`. -/
theorem stamped_two (hd : 0 < d) (hn : 0 < n) (rep : Rep d true x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) {v : Bool} (one : ∀ q, y q ≠ some (!v))
    {p q : Fin n} (hp : y p = some v) (hq : y q = none) :
    ∃ m : Fin (d + 1) → Fin n, Keeps d true t x τ x' τ' y (fun j => y (m j)) ∧ (∃ j, y (m j) = some v) ∧ ∃ j, y (m j) = none := by
  rcases stamped_old hd hn rep old one with no | ⟨T, S₀, -, silent, hT, size, big⟩
  · refine ⟨fun j => if j = 0 then p else q, rep_stamped.2 fun w S h => ?_, ⟨0, by simp [hp]⟩, Fin.last d, by simp [show Fin.last d ≠ 0 from Fin.ne_of_val_ne (Nat.ne_of_gt hd), hq]⟩
    by_cases e : w = v
    · subst e
      refine ⟨fun _ => true, latest_written old' (q := 0) rfl (by simp [hp]) fun e j _ => ?_, enough_d hn (by rw [count_true]; omega) S⟩
      subst e; by_cases h : j = 0 <;> simp [h, hp, hq]
    · rw [Bool.eq_not.2 e] at h; exact absurd h (no S)
  · have few : count T ≤ d := by
      have := two_fit (d := d) hn (count_disjoint (P := S₀) (Q := fun r => r == p) fun r hr => by simp; intro e; rw [e] at hr; rw [silent p hr] at hp; cases hp)
      have := (slot_pos (d := d) hn hd).2 (count_pos (P := fun r => r == p).2 ⟨p, by simp⟩); omega
    obtain ⟨k, j, hj⟩ := stamped_split (x := x) (τ := τ) hn old' hp hq hT few big
    obtain ⟨j', hj', -⟩ := hT
    exact ⟨_, k, ⟨j, by simp [hj, hp]⟩, j', by simp [hj', hq]⟩
/-- If everybody may write what it likes, one machine or more write 0 and the others 1, in the right numbers. A tie gives 0, so every group with a 0 among the new inputs has the latest value 0. -/
theorem stamped_filled (hd : 0 < d) (hn : 0 < n) (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (y : Fin n → Vote) :
    ∃ y' : Fin (d + 1) → Vote, Keeps d true t x τ x' τ' y y' ∧ Filled y' ∧ Mixed y' ∧ ∀ v, slot d n (num y (some v)) ≤ num y' (some v) := by
  obtain ⟨g, rich, -, cover⟩ := exists_rich_full hd hn y true
  refine ⟨full g, rep_stamped.2 fun w S h => ?_, rich⟩
  cases w with
  | false => obtain ⟨j, hj⟩ := rich.2.1 false; exact ⟨fun _ => true, latest_written old' (q := j) rfl hj nofun, enough_d hn (by rw [count_true]; omega) S⟩
  | true =>
    obtain ⟨j, hj⟩ := rich.2.1 true
    refine ⟨fun j => full g j == some true, latest_written old' (q := j) (by simp [hj]) hj fun _ r hr => by rw [beq_iff_eq.1 hr]; nofun, cover S fun r hr e => ?_⟩
    have := (written_latest old h hr e).2 rfl; cases this
/-- At the start all times are 0. -/
theorem stamped_start (hd : 0 < d) (hn : 0 < n) (x : Fin n → Bool) : ∃ x' : Fin (d + 1) → Bool, Rep d true x (fun _ => 0) x' (fun _ => 0) := by
  obtain ⟨g, fit, mix, -⟩ := exists_fit hd hn x true
  refine ⟨g, rep_stamped.2 fun w S ⟨q, hq, e, top⟩ => ?_⟩
  cases w with
  | false => obtain ⟨j, hj⟩ := mix false; exact ⟨fun _ => true, ⟨j, rfl, Option.some.inj hj, fun _ _ => .inr ⟨rfl, .inl rfl⟩⟩, enough_d hn (by rw [count_true]; omega) S⟩
  | true =>
    obtain ⟨j, hj⟩ := mix true
    refine ⟨fun j => full g j == some true, ⟨j, by simp [hj], Option.some.inj hj, fun r hr => .inr ⟨rfl, .inr (Option.some.inj (beq_iff_eq.1 hr))⟩⟩, Nat.le_trans (slot_mono (count_mono fun r hr => ?_)) (fit (some true))⟩
    have := top r hr; simp at this; simp [full, this]

/-! ### Both kinds of inputs -/

/-- Whom to copy, when old inputs are kept where nothing is written. Any group `A` gets its share, and a chosen member `q` of it is copied. If `A` has a member that writes nothing (or if all write), machine 0 copies a member of `A`. -/
theorem keep_sample (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (y : Fin n → Vote) (A : Fin n → Bool) (q : Fin n) (hq : A q = true) :
    ∃ m : Fin (d + 1) → Fin n, Keeps d stamped t x τ x' τ' y (fun j => y (m j)) ∧ slot d n (count A) ≤ count (fun j => A (m j)) ∧ (∃ j, m j = q) ∧
      (((∃ r, A r = true ∧ y r = none) ∨ ∀ r, y r ≠ none) → A (m 0) = true) := by
  cases stamped with
  | true => exact stamped_keep hd hn rep old old' y A q hq
  | false => simp only [Keeps, Rep, Bool.false_eq_true, if_false] at rep ⊢; exact sample_keep hd hn rep y A q hq
/-- If some machines write `v` and the others nothing, the small system can keep up with both kinds present. -/
theorem keep_two (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) {v : Bool} (one : ∀ q, y q ≠ some (!v))
    {p q : Fin n} (hp : y p = some v) (hq : y q = none) :
    ∃ m : Fin (d + 1) → Fin n, Keeps d stamped t x τ x' τ' y (fun j => y (m j)) ∧ (∃ j, y (m j) = some v) ∧ ∃ j, y (m j) = none := by
  cases stamped with
  | true => exact stamped_two hd hn rep old old' one hp hq
  | false => simp only [Keeps, Rep, Bool.false_eq_true, if_false] at rep ⊢; exact good_copy_two hd hn rep none one hp hq
/-- If everybody may write what it likes, the small system can keep up with no blanks, both values, and the share of each value written. -/
theorem keep_filled (hd : 0 < d) (hn : 0 < n) (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (y : Fin n → Vote) :
    ∃ y' : Fin (d + 1) → Vote, Keeps d stamped t x τ x' τ' y y' ∧ Filled y' ∧ Mixed y' ∧ ∀ v, slot d n (num y (some v)) ≤ num y' (some v) := by
  cases stamped with
  | true => exact stamped_filled hd hn old old' y
  | false =>
    obtain ⟨g, fit, mix, _⟩ := exists_fit hd hn (next x y) true
    refine ⟨full g, ?_, nofun, mix, fun v => share_mono (fit (some v)) (fun r hr => by simp [full, next, beq_iff_eq.1 hr]) fun _ => id⟩
    simp only [Keeps, Rep, Bool.false_eq_true, if_false]; exact fit
/-- At the start the small system can represent the inputs. -/
theorem rep_start (hd : 0 < d) (hn : 0 < n) (x : Fin n → Bool) : ∃ x' : Fin (d + 1) → Bool, Rep d stamped x (fun _ => 0) x' (fun _ => 0) := by
  cases stamped with
  | true => exact stamped_start hd hn x
  | false => obtain ⟨g, fit, -⟩ := exists_fit hd hn x true; exact ⟨g, by simpa [Rep] using fit⟩

/-- If nothing is written, nothing changes. -/
theorem next_blank {n : Nat} (x : Fin n → Bool) (τ : Fin n → Nat) (t : Nat) : next x (fun _ => none) = x ∧ stamp t τ (fun _ => none) = τ := ⟨rfl, funext fun _ => if_pos rfl⟩
theorem keeps_blank (rep : Rep d stamped x τ x' τ') : Keeps d stamped t x τ x' τ' (fun _ => none) fun _ => none := by
  rw [Keeps, (next_blank x τ t).1, (next_blank x τ t).2, (next_blank x' τ' t).1, (next_blank x' τ' t).2]; exact rep
/-- Some small machine has the same input as a given large one. -/
theorem Rep.leader (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (l : Fin n) : ∃ l', x' l' = x l := by
  cases stamped with
  | false =>
    have rep : Fits (full x) (full x') := by simpa [Rep] using rep
    obtain ⟨j, hj⟩ := share_pos hd hn (rep (some (x l))) ⟨l, rfl⟩
    exact ⟨j, Option.some.inj hj⟩
  | true =>
    have rep : ∀ w S, Latest x τ S w → ∃ S', Latest x' τ' S' w ∧ slot d n (count S) ≤ count S' := by simpa [Rep] using rep
    obtain ⟨S', ⟨j, -, h, -⟩, -⟩ := rep (x l) (fun q => q == l) ⟨l, by simp, rfl, fun r hr => by simp at hr; subst hr; right; refine ⟨rfl, ?_⟩; cases x r <;> simp⟩
    exact ⟨j, h⟩

/-! ### Mostly -/

/-- If `d` machines write `w` and nothing was newer, the inputs are mostly `w`. -/
theorem mostly_written (hd : 0 < d) (old' : ∀ j, τ' j ≤ t) {i' : Fin (d + 1) → Vote} {w : Bool} (h : d ≤ num i' (some w)) : Mostly d stamped (next x' i') (stamp t τ' i') w := by
  obtain ⟨j, hj⟩ := num_pos.1 (Nat.lt_of_lt_of_le hd h)
  have L : stamped = true → Latest (next x' i') (stamp t τ' i') (fun j => i' j == some w) w := fun _ => latest_written old' (q := j) (by simp [hj]) hj fun e r hr => by rw [beq_iff_eq.1 hr, e]; nofun
  refine ⟨fun j => i' j == some w, h, ?_, ?_⟩
  · cases stamped with
    | false => exact count_congr fun j => by by_cases e : i' j = some w <;> simp [e, next]
    | true => simp [inputs, latest, L rfl]
  · cases stamped with
    | false => exact count_zero.2 fun j => by by_cases e : i' j = some w <;> simp [e, next]
    | true =>
      simp only [inputs, if_true, latest]; rw [if_neg]; rintro ⟨r, hr, e, -⟩
      simp [next, beq_iff_eq.1 hr] at e
end Machines
