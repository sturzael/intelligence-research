import LDone
/-! The turns at the fork, when the input side goes on with a line. Each lemma assumes that certain pairs of votes are available to every small machine and finds good fields made of them, or a snare.
Nothing here depends on how the votes were sent. -/
namespace Machines
variable {n d : Nat} {stamped : Bool} {t : Nat} {x : Fin n → Bool} {τ : Fin n → Nat} {x' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat} {l : Fin n} {l₀ : Fin (d + 1)}
  {a b : Option Line} {P : Line} {y z i : Fin n → Vote} {u : Vote} {v w : Bool} {M : Fin (d + 1) → Prop} {Av : Vote → Vote → Prop}

/-! ### Help -/

theorem helps_cases (b : Option Line) (v : Bool) : helps b v = (· == some v) ∨ helps b v = (· != none) := by
  rcases b with _ | (_ | _)
  · exact .inl rfl
  all_goals unfold helps; dsimp only; split <;> simp
/-- `v` has enough help if it has its own share and, should `!v` occur in the large system, no small machine is blank. -/
theorem helps_share (hn : 0 < n) (b : Option Line) {z' : Fin (d + 1) → Vote} (h : slot d n (num z (some v)) ≤ num z' (some v))
    (f : (∃ q, z q = some (!v)) → Filled z') : slot d n (count fun q => helps b v (z q)) ≤ count fun j => helps b v (z' j) := by
  rcases helps_cases b v with e | e <;> rw [e]
  · exact h
  by_cases m : ∃ q, z q = some (!v)
  · rw [count_congr (P := fun j => z' j != none) (Q := fun _ => true) fun j => by simpa using f m j, count_true]
    exact Nat.le_succ_of_le (slot_le hn (count_le _))
  · exact share_mono h (fun q hq => beq_iff_eq.2 ((vote_cases (bne_iff_ne.1 hq) v).resolve_right fun e => m ⟨q, e⟩)) fun j hj => by simp [beq_iff_eq.1 hj]
theorem helps_all (hn : 0 < n) (b : Option Line) (v : Bool) (z : Fin n → Vote) : slot d n (count fun q => helps b v (z q)) ≤ count fun _ : Fin (d + 1) => helps b v (some v) :=
  helps_share hn b (by rw [num_const]; exact Nat.le_succ_of_le (slot_le hn (num_le _ _))) nofun

/-- `z'` brings `v`: it has its share, and if `!v` was sent too, nobody is blank. If the line starts with a `cast` round, the leaders have `v`. -/
theorem Ready.of_share (hd : 0 < d) (hn : 0 < n) {l' : Fin (d + 1)} {z' : Fin (d + 1) → Vote} (hz : ∃ q, z q = some v) (h : slot d n (num z (some v)) ≤ num z' (some v)) (f : (∃ q, z q = some (!v)) → Filled z')
    (c : ∀ Q, b = some Q → Q.first = .cast → z l = some v ∧ z' l' = some v) : Ready l l' b z (some v) z' := by
  have hv := share_pos hd hn h hz
  cases b with
  | none => obtain ⟨j, hj⟩ := hv; exact ⟨j, hj, nofun⟩
  | some Q =>
    by_cases e : Q.first = .cast
    · obtain ⟨h1, h2⟩ := c Q rfl e; exact .inr (.inl ⟨e, h2.trans h1.symm⟩)
    · exact .inr (.inr ⟨e, .inr (.inr (.inr ⟨v, rfl, hv, helps_share hn _ h f⟩))⟩)
/-- It is enough if everybody has `v`. -/
theorem Ready.all (hn : 0 < n) {l' : Fin (d + 1)} (c : ∀ Q, b = some Q → Q.first = .cast → z l = some v) : Ready l l' b z (some v) fun _ => some v := by
  cases b with
  | none => exact ⟨0, rfl, nofun⟩
  | some Q =>
    by_cases e : Q.first = .cast
    · exact .inr (.inl ⟨e, (c Q rfl e).symm⟩)
    · exact .inr (.inr ⟨e, .inr (.inr (.inr ⟨v, rfl, ⟨0, rfl⟩, helps_all hn _ v z⟩))⟩)
/-- If everybody is blank, everybody stays undecided. -/
theorem Ready.blank {l' : Fin (d + 1)} : Ready l l' b z none fun _ => none := by
  cases b with
  | none => exact ⟨0, rfl, fun _ => rfl⟩
  | some Q => exact .inl ⟨rfl, fun _ => rfl⟩

/-! ### Turns with a given leader -/

/-- If a value can be written in `y'` while the other one is written in `z'`, the small system can trap itself. -/
theorem turn_cross (m0 : M l₀) (av : Av (some (!v)) (some v)) : Turn stamped t x τ x' τ' M Av l a b y z i u := by
  have big : ∀ w, d ≤ num (fun _ : Fin (d + 1) => some w) (some w) := fun w => by rw [num_const]; omega
  refine ⟨l₀, m0, fun _ => some (!v), fun _ => some v, fun _ => av, .inr (.inr ⟨!v, ?_, ?_⟩)⟩
  · cases a with
    | none => exact big _
    | some P => exact ⟨fun _ => rfl, .inl (big _)⟩
  · rw [Bool.not_not]; cases b with
    | none => exact ⟨0, rfl⟩
    | some Q => exact ⟨fun _ => rfl, .inl (big _)⟩
/-- If the large system writes no input, all can be blank in `y'` and have `u` in `z'`. -/
theorem turn_idle (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (m0 : M l₀) (av : Av none u) (o : ∀ p, i p = none) (hy : a = none → ∀ p, y p = none)
    (cl : ∀ Q, b = some Q → Q.first = .cast → ∀ v, u = some v → z l = some v) : Turn stamped t x τ x' τ' M Av l a b y z i u := by
  refine ⟨l₀, m0, fun _ => none, fun _ => u, fun _ => av, .inl ⟨?_, ?_⟩⟩
  · cases a with
    | none => rw [LGood, funext (hy rfl)]; exact keeps_blank rep
    | some P => exact .inl ⟨fun _ => rfl, o⟩
  · cases u with
    | none => exact .blank
    | some v => exact .all hn fun Q e c => cl Q e c v rfl
/-- If everybody has `w` in both fields, everybody can take that. -/
theorem turn_const (hd : 0 < d) (hn : 0 < n) (rep : Rep d stamped x τ x' τ') (old : ∀ p, τ p ≤ t) (old' : ∀ j, τ' j ≤ t) (m0 : M l₀) (av : Av (some w) (some w)) (hy : ∀ p, y p = some w) (hz : ∀ p, z p = some w)
    (hu : b = none → u = some w) : Turn stamped t x τ x' τ' M Av l a b y z i u := by
  have ex : ∀ {z : Fin n → Vote}, (∀ p, z p = some w) → Exact z fun _ : Fin (d + 1) => some w := fun {z} hz => by
    refine ⟨.inl fun q => by simp [hz], fits_of hn fun q => ?_⟩
    rw [hz q, num_const]; exact Nat.le_succ_of_le (slot_le hn (num_le _ _))
  refine ⟨l₀, m0, fun _ => some w, fun _ => some w, fun _ => av, .inl ⟨?_, ?_⟩⟩
  · cases a with
    | none => obtain ⟨m, k, -⟩ := keep_sample hd hn rep old old' y (fun _ => true) ⟨0, hn⟩ rfl; simpa [hy] using k
    | some P =>
      by_cases c : P.first = .cast
      · exact .inr (.inl ⟨c, (hy l).symm⟩)
      · exact .inr (.inr ⟨c, .inl (ex hy)⟩)
  · cases b with
    | none => rw [hu rfl]; exact ⟨0, rfl, nofun⟩
    | some Q =>
      by_cases c : Q.first = .cast
      · exact .inr (.inl ⟨c, (hz l).symm⟩)
      · exact .inr (.inr ⟨c, .inl (ex hz)⟩)
/-- If both sides go on with a `cast` round, only the leader's pair counts, and everybody can take it. -/
theorem turn_cast {Q : Line} (m0 : M l₀) (av : Av (y l) (z l)) (cP : P.first = .cast) (cQ : Q.first = .cast) : Turn stamped t x τ x' τ' M Av l (some P) (some Q) y z i u :=
  ⟨l₀, m0, fun _ => y l, fun _ => z l, fun _ => av, .inl ⟨.inr (.inl ⟨cP, rfl⟩), .inr (.inl ⟨cQ, rfl⟩)⟩⟩

/-- `f` small machines copy `a`, the next ones up to `e` copy `b`, and the others copy `c`. -/
theorem exists_three {α : Type} (a b c : α) {f e : Nat} (fe : f ≤ e) (he : e ≤ d + 1) :
    ∃ m : Fin (d + 1) → α, ∀ P : α → Bool, count (fun j => P (m j)) = (if P a then f else 0) + (if P b then e - f else 0) + if P c then d + 1 - e else 0 := by
  obtain ⟨E, -, hE⟩ := exists_sub (fun _ : Fin (d + 1) => true) e (by rw [count_true]; exact he)
  obtain ⟨F, sub, hF⟩ := exists_sub E f (by omega)
  refine ⟨fun j => if F j then a else if E j then b else c, fun P => ?_⟩
  have s1 := count_split (fun j => P (if F j then a else if E j then b else c)) F
  have s2 := count_split (fun j => P (if F j then a else if E j then b else c) && !F j) E
  have dE := count_not E; have dF := count_diff sub
  have e1 : count (fun j => P (if F j then a else if E j then b else c) && F j) = if P a then f else 0 := by
    cases h : P a
    · simp only [Bool.false_eq_true, if_false]; exact count_zero.2 fun j => by cases hj : F j <;> simp [h]
    · simp only [if_true]; rw [← hF]; exact count_congr fun j => by cases hj : F j <;> simp [h]
  have e2 : count (fun j => (P (if F j then a else if E j then b else c) && !F j) && E j) = if P b then e - f else 0 := by
    cases h : P b
    · simp only [Bool.false_eq_true, if_false]; exact count_zero.2 fun j => by cases hj : F j <;> cases hk : E j <;> simp [h]
    · simp only [if_true]; rw [count_congr (Q := fun j => E j && !F j) fun j => by dsimp only; cases F j <;> cases E j <;> simp [h]]; omega
  have e3 : count (fun j => (P (if F j then a else if E j then b else c) && !F j) && !E j) = if P c then d + 1 - e else 0 := by
    cases h : P c
    · simp only [Bool.false_eq_true, if_false]; exact count_zero.2 fun j => by cases hj : F j <;> cases hk : E j <;> simp [h]
    · simp only [if_true]; rw [count_congr (Q := fun j => !E j) fun j => by have := sub j; revert this; dsimp only; cases F j <;> cases E j <;> simp [h]]; omega
  rw [s1, e1, s2, e2, e3, Nat.add_assoc]
/-- If `p` is blank wherever `o` is, machines can be copied so that in both fields the blanks get their share, and so do the others. -/
theorem share_nested (hn : 0 < n) {o p : Fin n → Vote} (nest : ∀ q, o q = none → p q = none) :
    ∃ m : Fin (d + 1) → Fin n, ∀ s, s = o ∨ s = p → ∀ e, slot d n (num (fun q => some (s q == none)) (some e)) ≤ num (fun j => some (s (m j) == none)) (some e) := by
  have rep : ∀ C : Fin n → Bool, ∃ q, (∃ q, C q = true) → C q = true := fun C =>
    if h : ∃ q, C q = true then h.imp fun _ h _ => h else ⟨⟨0, hn⟩, fun h' => absurd h' h⟩
  have zero : ∀ C : Fin n → Bool, ¬ (∃ q, C q = true) → slot d n (count C) = 0 := fun C h => by
    rw [count_zero.2 fun q => Bool.eq_false_iff.2 fun e => h ⟨q, e⟩, slot_zero hn]
  have f1 := two_fit (d := d) hn (count_disjoint (P := fun q => !(p q == none)) (Q := fun q => p q == none) fun q hq => by cases h : p q == none <;> simp [h] at hq ⊢)
  have f2 := two_fit (d := d) hn (count_disjoint (P := fun q => !(o q == none)) (Q := fun q => o q == none) fun q hq => by cases h : o q == none <;> simp [h] at hq ⊢)
  have n1 : ∀ {m : Nat} (s : Fin m → Vote), num (fun q => some (s q == none)) (some true) = count fun q => s q == none := fun s => count_congr fun q => by show (some (s q == none) == some true) = (s q == none); cases s q == none <;> rfl
  have n2 : ∀ {m : Nat} (s : Fin m → Vote), num (fun q => some (s q == none)) (some false) = count fun q => !(s q == none) := fun s => count_congr fun q => by show (some (s q == none) == some false) = !(s q == none); cases s q == none <;> rfl
  have nest : ∀ q, (o q == none) = true → (p q == none) = true := fun q h => by rw [nest q (beq_iff_eq.1 h)]; rfl
  have nest' : ∀ q, (p q == none) = false → (o q == none) = false := fun q h => Bool.eq_false_iff.2 fun h' => by rw [nest q h'] at h; cases h
  have mono : slot d n (count fun q => !(p q == none)) ≤ slot d n (count fun q => !(o q == none)) := slot_mono (count_mono fun q hq => by
    rw [nest' q (by simpa only [Bool.not_eq_true'] using hq)]; rfl)
  -- The three kinds of machines: not blank in `p`, blank only in `p`, blank in both. Each has a member, or it does not count.
  obtain ⟨a, ha⟩ := rep fun q => !(p q == none)
  obtain ⟨b, hb⟩ := rep fun q => !(o q == none) && p q == none
  obtain ⟨c, hc⟩ := rep fun q => o q == none
  have za := zero fun q => !(p q == none); have zc := zero fun q => o q == none
  have add := slot_add (d := d) hn (count fun q => !(p q == none)) (count fun q => !(o q == none) && p q == none)
  have sum : count (fun q => !(o q == none)) = count (fun q => !(p q == none)) + count fun q => !(o q == none) && p q == none := by
    rw [count_split (fun q => !(o q == none)) fun q => p q == none, Nat.add_comm]; congr 1
    refine count_congr fun q => ?_
    have := nest q; revert this; cases o q == none <;> cases p q == none <;> simp
  have zb := zero fun q => !(o q == none) && p q == none
  rw [← sum] at add
  have top := slot_le (d := d) hn (count_le fun q => !(o q == none))
  have all : ¬ (∃ q, (o q == none) = true) → slot d n (count fun q => !(o q == none)) = d := fun h => by
    rw [count_congr (Q := fun _ => true) fun q => by rw [Bool.eq_false_iff.2 (not_exists.1 h q)]; rfl, count_true, slot_all hn]
  -- If a kind is missing, its place goes to the kind before.
  have key : ∃ m : Fin (d + 1) → Fin n,
      slot d n (count fun q => !(p q == none)) ≤ count (fun j => !(p (m j) == none)) ∧ slot d n (count fun q => p q == none) ≤ count (fun j => p (m j) == none) ∧
      slot d n (count fun q => !(o q == none)) ≤ count (fun j => !(o (m j) == none)) ∧ slot d n (count fun q => o q == none) ≤ count (fun j => o (m j) == none) := by
    have zp := zero fun q => p q == none
    generalize hA : slot d n (count fun q => !(p q == none)) = α at *
    generalize hB : slot d n (count fun q => !(o q == none) && p q == none) = β at *
    generalize hE : slot d n (count fun q => !(o q == none)) = ε at *
    generalize hG : slot d n (count fun q => o q == none) = γ at *
    generalize hP : slot d n (count fun q => p q == none) = π at *
    have pa : (∃ q, (!(p q == none)) = true) → (p a == none) = false ∧ (o a == none) = false := fun h => by
      have := ha h; rw [Bool.not_eq_true'] at this; exact ⟨this, nest' a this⟩
    have pb : (∃ q, (!(o q == none) && p q == none) = true) → (o b == none) = false ∧ (p b == none) = true := fun h => by
      have := hb h; simpa only [Bool.and_eq_true, Bool.not_eq_true'] using this
    have pc : (∃ q, (o q == none) = true) → (o c == none) = true ∧ (p c == none) = true := fun h => ⟨hc h, nest c (hc h)⟩
    have noB : ¬ (∃ q, (!(o q == none) && p q == none) = true) → ∀ q, (p q == none) = true → (o q == none) = true := fun h q hp => by
      cases e : o q == none
      · exact absurd ⟨q, by rw [e, hp]; rfl⟩ h
      · rfl
    by_cases A : ∃ q, (!(p q == none)) = true <;> by_cases B : ∃ q, (!(o q == none) && p q == none) = true <;> by_cases C : ∃ q, (o q == none) = true
    · obtain ⟨m, cm⟩ := exists_three a b c mono (show ε ≤ d + 1 by omega)
      refine ⟨m, ?_⟩; rw [cm fun q => !(p q == none), cm fun q => p q == none, cm fun q => !(o q == none), cm fun q => o q == none]
      simp only [pa A, pb B, pc C, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]; omega
    · obtain ⟨m, cm⟩ := exists_three a b b (show α ≤ ε by omega) (show ε ≤ d + 1 by omega)
      have := zc C
      refine ⟨m, ?_⟩; rw [cm fun q => !(p q == none), cm fun q => p q == none, cm fun q => !(o q == none), cm fun q => o q == none]
      simp only [pa A, pb B, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]; omega
    · obtain ⟨m, cm⟩ := exists_three a a c (show α ≤ ε by omega) (show ε ≤ d + 1 by omega)
      have := zb B
      have same : π = γ := by rw [← hP, ← hG]; exact congrArg _ (count_congr fun q => Bool.eq_iff_iff.2 ⟨noB B q, nest q⟩)
      refine ⟨m, ?_⟩; rw [cm fun q => !(p q == none), cm fun q => p q == none, cm fun q => !(o q == none), cm fun q => o q == none]
      simp only [pa A, pc C, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]; omega
    · obtain ⟨m, cm⟩ := exists_three a a a (show α ≤ ε by omega) (show ε ≤ d + 1 by omega)
      have := zc C; have := zp fun ⟨q, h⟩ => C ⟨q, noB B q h⟩
      refine ⟨m, ?_⟩; rw [cm fun q => !(p q == none), cm fun q => p q == none, cm fun q => !(o q == none), cm fun q => o q == none]
      simp only [pa A, Bool.not_false, Bool.false_eq_true, if_true, if_false]; omega
    · obtain ⟨m, cm⟩ := exists_three b b c (show α ≤ ε by omega) (show ε ≤ d + 1 by omega)
      have := za A
      refine ⟨m, ?_⟩; rw [cm fun q => !(p q == none), cm fun q => p q == none, cm fun q => !(o q == none), cm fun q => o q == none]
      simp only [pb B, pc C, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]; omega
    · obtain ⟨m, cm⟩ := exists_three b b b (show α ≤ ε by omega) (show ε ≤ d + 1 by omega)
      have := za A; have := zc C
      refine ⟨m, ?_⟩; rw [cm fun q => !(p q == none), cm fun q => p q == none, cm fun q => !(o q == none), cm fun q => o q == none]
      simp only [pb B, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]; omega
    · obtain ⟨m, cm⟩ := exists_three c c c (show α ≤ ε by omega) (show ε ≤ d + 1 by omega)
      have := za A; have := zb B
      refine ⟨m, ?_⟩; rw [cm fun q => !(p q == none), cm fun q => p q == none, cm fun q => !(o q == none), cm fun q => o q == none]
      simp only [pc C, Bool.not_true, Bool.false_eq_true, if_true, if_false]; omega
    · exfalso
      cases h : p ⟨0, hn⟩ == none
      · exact A ⟨_, by rw [h]; rfl⟩
      · exact C ⟨_, noB B _ h⟩
  obtain ⟨m, k1, k2, k3, k4⟩ := key
  refine ⟨m, fun s hs e => ?_⟩
  rcases hs with rfl | rfl <;> cases e <;> simp only [n1, n2] <;> assumption
/-- Two fields with at most one value each can be copied exactly together, if the blanks of one are blank in the other. One small machine can copy a given vote of the first or of the second. -/
theorem sample_nested (hd : 0 < d) (hn : 0 < n) (sy : Single y) (sz : Single z) (nest : (∀ q, y q = none → z q = none) ∨ ∀ q, z q = none → y q = none) (r : Fin n) (j₀ : Fin (d + 1)) :
    ∃ m : Fin (d + 1) → Fin n, Exact y (fun j => y (m j)) ∧ Exact z (fun j => z (m j)) ∧ y (m j₀) = y r := by
  obtain ⟨m, h⟩ : ∃ m : Fin (d + 1) → Fin n, ∀ s, s = y ∨ s = z → ∀ e, slot d n (num (fun q => some (s q == none)) (some e)) ≤ num (fun j => some (s (m j) == none)) (some e) := by
    rcases nest with nest | nest
    · exact share_nested hn nest
    · obtain ⟨m, h⟩ := share_nested hn nest; exact ⟨m, fun s hs => h s hs.symm⟩
  have ey := Single.exact hn sy (h y (.inl rfl)); have ez := Single.exact hn sz (h z (.inr rfl))
  -- Some machine copies the vote of `r`. Let it change places with `j₀`.
  obtain ⟨j, hj⟩ := share_pos hd hn (ey.2 (y r)) ⟨r, rfl⟩
  refine ⟨fun i => m (if i = j₀ then j else if i = j then j₀ else i), ⟨ey.1, fun u => ?_⟩, ⟨ez.1, fun u => ?_⟩, by simpa using hj⟩
  · exact Nat.le_trans (ey.2 u) (Nat.le_of_eq (count_swap j₀ j fun i => y (m i) == u).symm)
  · exact Nat.le_trans (ez.2 u) (Nat.le_of_eq (count_swap j₀ j fun i => z (m i) == u).symm)
/-- If both fields have at most one value and one is blank wherever the other is, both can be copied exactly. -/
theorem turn_nested (hd : 0 < d) (hn : 0 < n) (m0 : M l₀) (av : ∀ q, Av (y q) (z q)) (sy : Single y) (sz : Single z) (nest : (∀ q, y q = none → z q = none) ∨ ∀ q, z q = none → y q = none)
    (nb : ¬ (P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast)) (r7 : b = none → P.first ≠ .cast) (hb : b = none → ∃ q, z q = u) : Turn stamped t x τ x' τ' M Av l (some P) b y z i u := by
  cases b with
  | none =>
    obtain ⟨q, hq⟩ := hb rfl
    obtain ⟨m, ez, ey, e⟩ := sample_nested hd hn sz sy nest.symm q (0 : Fin (d + 1))
    exact ⟨l₀, m0, _, _, fun j => av (m j), .inl ⟨.inr (.inr ⟨r7 rfl, .inl ey⟩), 0, e.trans hq, fun _ => rfl⟩⟩
  | some Q =>
    by_cases c : Q.first = .cast
    · obtain ⟨m, ez, ey, e⟩ := sample_nested hd hn sz sy nest.symm l l₀
      exact ⟨l₀, m0, _, _, fun j => av (m j), .inl ⟨.inr (.inr ⟨fun h => nb ⟨h, Q, rfl, c⟩, .inl ey⟩), .inr (.inl ⟨c, e⟩)⟩⟩
    · obtain ⟨m, ey, ez, e⟩ := sample_nested hd hn sy sz nest l l₀
      refine ⟨l₀, m0, _, _, fun j => av (m j), .inl ⟨?_, .inr (.inr ⟨c, .inl ez⟩)⟩⟩
      by_cases h : P.first = .cast
      · exact .inr (.inl ⟨h, e⟩)
      · exact .inr (.inr ⟨h, .inl ey⟩)

/-! ### Turns where any machine may lead -/

/-- `d` machines take one pair of votes and machine `j₀` another. -/
theorem one_other (hd : 0 < d) {p q p' q' : Vote} (av : Av p q) (av' : Av p' q') (j₀ : Fin (d + 1)) :
    ∃ y' z' : Fin (d + 1) → Vote, (∀ j, Av (y' j) (z' j)) ∧ (y' j₀ = p' ∧ z' j₀ = q') ∧ (∃ j, y' j = p ∧ z' j = q) ∧ d ≤ num y' p ∧ d ≤ num z' q ∧
      (p ≠ none → num y' none ≤ 1) ∧ (q ≠ none → num z' none ≤ 1) := by
  have other : ∃ j, j ≠ j₀ := if h : j₀ = 0 then ⟨Fin.last d, h ▸ Fin.ne_of_val_ne (Nat.ne_of_gt hd)⟩ else ⟨0, Ne.symm h⟩
  have big : ∀ a b : Vote, d ≤ num (fun j => if j = j₀ then b else a) a := fun a b => by
    have e := count_not fun q => q == j₀; rw [count_eq] at e
    exact Nat.le_trans (by omega) (count_mono (P := fun q => !(q == j₀)) fun q hq => by simp at hq; simp [hq])
  have few : ∀ a b : Vote, a ≠ none → num (fun j => if j = j₀ then b else a) none ≤ 1 := fun a b h => by
    exact Nat.le_trans (count_mono fun q hq => by by_cases e : q = j₀ <;> simp_all) (Nat.le_of_eq (count_eq j₀))
  refine ⟨fun j => if j = j₀ then p' else p, fun j => if j = j₀ then q' else q, fun j => ?_, by simp, other.imp fun j h => by simp [h], big _ _, big _ _, few _ _, few _ _⟩
  by_cases h : j = j₀ <;> simp [h, av, av']
/-- **The snare**: `d` machines take `(w, w)` and one takes `(·, !w)`. Then `w` goes to all inputs, and `!w` to the decisions if that side never stops. -/
theorem snare_out (hd : 0 < d) (nb : ∀ P, a = some P → ¬ (P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast)) (av : Av (some w) (some w)) {e : Vote} (av' : Av e (some (!w))) (op : ∀ Q, b = some Q → Q.stops = false) :
    Turn stamped t x τ x' τ' (fun _ => True) Av l a b y z i u := by
  obtain ⟨y', z', h, ⟨-, hz⟩, ⟨j, hj, -⟩, big, -, -, few⟩ := one_other hd av av' 0
  -- The leader: machine 0 if the decision side needs `!w` there, otherwise a machine with `w`.
  have lead : ∃ l' : Fin (d + 1), (∀ P, a = some P → P.first = .cast → y' l' = some w) ∧ ∀ Q, b = some Q → Q.first = .cast → z' l' = some (!w) := by
    by_cases c : ∃ Q, b = some Q ∧ Q.first = .cast
    · exact ⟨0, fun P hP e => absurd ⟨e, c⟩ (nb P hP), fun _ _ _ => hz⟩
    · exact ⟨j, fun _ _ _ => hj, fun Q hQ e => absurd ⟨Q, hQ, e⟩ c⟩
  obtain ⟨l', ha, hb⟩ := lead
  refine ⟨l', trivial, y', z', h, .inr (.inr ⟨w, ?_, ?_⟩)⟩
  · cases a with
    | none => exact big
    | some P => exact ⟨ha P rfl, .inl big⟩
  · cases b with
    | none => exact ⟨0, hz⟩
    | some Q => exact ⟨hb Q rfl, .inr ⟨op Q rfl, ⟨0, hz⟩, few nofun⟩⟩
/-- **The other snare**: `d` machines take `(v, v)` and one takes `(!v, ·)`. Then `v` goes to the decisions, and `!v` to all inputs if that side never stops. -/
theorem snare_in (hd : 0 < d) (nb : ¬ (P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast)) (av : Av (some v) (some v)) {e : Vote} (av' : Av (some (!v)) e) (op : P.stops = false) :
    Turn stamped t x τ x' τ' (fun _ => True) Av l (some P) b y z i u := by
  obtain ⟨y', z', h, ⟨hy, -⟩, ⟨j, -, hj⟩, -, big, few, -⟩ := one_other hd av av' 0
  have lead : ∃ l' : Fin (d + 1), (P.first = .cast → y' l' = some (!v)) ∧ ∀ Q, b = some Q → Q.first = .cast → z' l' = some v := by
    by_cases c : P.first = .cast
    · exact ⟨0, fun _ => hy, fun Q hQ e => absurd ⟨c, Q, hQ, e⟩ nb⟩
    · exact ⟨j, fun e => absurd e c, fun _ _ _ => hj⟩
  obtain ⟨l', ha, hb⟩ := lead
  refine ⟨l', trivial, y', z', h, .inr (.inr ⟨!v, ⟨ha, .inr ⟨op, ⟨0, hy⟩, few nofun⟩⟩, ?_⟩)⟩
  rw [Bool.not_not]
  cases b with
  | none => exact ⟨j, hj⟩
  | some Q => exact ⟨hb Q rfl, .inl big⟩

/-- A line that stops does not start with a `cast` round. -/
theorem stops_first (h : P.stops = true) : P.first ≠ .cast := by cases P <;> simp_all [Line.stops, Line.first]
/-- What is not written by a line that never stops can be used for a snare, so let it stop if nothing is written. Then a rich `y'` is good, if the leader is right. -/
theorem good_rich (w : (∃ p, i p ≠ none) ∨ P.stops = true) {l' : Fin (d + 1)} {y' : Fin (d + 1) → Vote} (rich : Rich y y') (c : P.first = .cast → y' l' = y l) : LGood stamped t x τ x' τ' l l' (some P) y i y' := by
  by_cases e : P.first = .cast
  · exact .inr (.inl ⟨e, c e⟩)
  · exact .inr (.inr ⟨e, .inr ⟨rich, w⟩⟩)
/-- In a field with both values some machine has the vote of the large leader, if that one is not blank. -/
theorem find_leader {y' : Fin (d + 1) → Vote} (m : Mixed y') (h : y l ≠ none) : ∃ l', y' l' = y l := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h; rw [hv]; exact m v

/-- Both values can go into both fields at once. -/
theorem turn_diag (hd : 0 < d) (hn : 0 < n) (nb : ¬ (P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast)) (av : ∀ v, Av (some v) (some v))
    (hz : ∀ v, u = some v → (∃ q, z q = some v) ∧ ∀ q, z q = some v → y q ≠ some (!v)) : Turn stamped t x τ x' τ' (fun _ => True) Av l (some P) b y z i u := by
  cases sP : P.stops with
  | false => exact snare_in hd nb (av true) (av _) sP
  | true =>
    by_cases op : ∀ Q, b = some Q → Q.stops = false
    · exact snare_out (w := true) hd (fun P h => by cases h; exact nb) (av _) (av _) op
    · obtain ⟨Q, rfl, sQ⟩ : ∃ Q, b = some Q ∧ Q.stops = true := by simpa using op
      have both : ∀ {y' : Fin (d + 1) → Vote}, Filled y' → ∀ j, Av (y' j) (y' j) := fun {y'} f j => by obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (f j); rw [hv]; exact av v
      cases u with
      | none =>
        obtain ⟨y', rich, -⟩ := rich_at hd hn y 0 true
        exact ⟨0, trivial, y', y', both rich.1, .inl ⟨good_rich (.inr sP) rich fun e => absurd e (stops_first sP), .inr (.inr ⟨stops_first sQ, .inr (.inl ⟨rfl, sQ, rich.2.1⟩)⟩)⟩⟩
      | some v =>
        have ⟨hv, o⟩ := hz v rfl
        obtain ⟨y', rich, share, -⟩ := exists_rich hd hn y v (fun q => z q == some v) fun q hq => o q (beq_iff_eq.1 hq)
        exact ⟨0, trivial, y', y', both rich.1, .inl ⟨good_rich (.inr sP) rich fun e => absurd e (stops_first sP), .of_share hd hn hv share (fun _ => rich.1) fun Q' h e => by
          cases h; exact absurd e (stops_first sQ)⟩⟩
/-- Here `z` has only `v`, which is wanted, and `(v, v)` and `(!v, blank)` are available. -/
theorem turn_fill (hd : 0 < d) (hn : 0 < n) (nb : ¬ (P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast)) (av : Av (some v) (some v)) (av' : Av (some (!v)) none)
    (one : ∀ q, z q ≠ some (!v)) (hz : ∃ q, z q = some v) (apart : ∀ q, z q = some v → y q ≠ some (!v)) (cl : ∀ Q, b = some Q → Q.first = .cast → z l = some v)
    (hw : P.first = .cast → (∃ p, i p ≠ none) → y l ≠ none) : Turn stamped t x τ x' τ' (fun _ => True) Av l (some P) b y z i (some v) := by
  rcases Classical.em ((∃ p, i p ≠ none) ∨ P.stops = true) with w | w
  case inr => exact snare_in hd nb av av' (by simp at w; exact w.2)
  obtain ⟨y', rich, share, y0⟩ := exists_rich hd hn y v (fun q => z q == some v) fun q hq => apart q (beq_iff_eq.1 hq)
  have lead : ∃ l', (P.first = .cast → y' l' = y l) ∧ ∀ Q, b = some Q → Q.first = .cast → y' l' = some v := by
    by_cases c : P.first = .cast
    · obtain ⟨l', h⟩ := find_leader rich.2.1 (hw c (w.resolve_right fun h => stops_first h c))
      exact ⟨l', fun _ => h, fun Q hQ e => absurd ⟨c, Q, hQ, e⟩ nb⟩
    · exact ⟨0, fun e => absurd e c, fun _ _ _ => y0⟩
  obtain ⟨l', h1, h2⟩ := lead
  refine ⟨l', trivial, y', fun j => if y' j = some v then some v else none, fun j => ?_, .inl ⟨good_rich w rich h1, .of_share hd hn hz ?_ (fun h => absurd h (not_exists.2 one)) fun Q hQ e => ⟨cl Q hQ e, if_pos (h2 Q hQ e)⟩⟩⟩
  · rcases vote_cases (rich.1 j) v with e | e <;> simp [e, av, av']
  · exact Nat.le_trans share (count_mono fun j hj => by simp at hj; simp [hj])
/-- A rich field is good if something is written or the large field has no blanks. -/
theorem good_rich' (hn : 0 < n) (w : (∃ p, i p ≠ none) ∨ Filled y) {l' : Fin (d + 1)} {y' : Fin (d + 1) → Vote} (rich : Rich y y') (c : P.first = .cast → y' l' = y l) : LGood stamped t x τ x' τ' l l' (some P) y i y' := by
  by_cases e : P.first = .cast
  · exact .inr (.inl ⟨e, c e⟩)
  · exact .inr (.inr ⟨e, w.symm.imp (rich.exact hn) fun w => ⟨rich, .inl w⟩⟩)
/-- Somebody has to stay undecided, and each value can go into `y'` with nothing in `z'`. -/
theorem turn_quiet (hd : 0 < d) (hn : 0 < n) (av : ∀ v, Av (some v) none) (w : (∃ p, i p ≠ none) ∨ Filled y) (hw : P.first = .cast → (∃ p, i p ≠ none) → y l ≠ none) :
    Turn stamped t x τ x' τ' (fun _ => True) Av l (some P) b y z i none := by
  obtain ⟨y', rich, -⟩ := rich_at hd hn y 0 true
  have lead : ∃ l', P.first = .cast → y' l' = y l := by
    by_cases c : P.first = .cast
    · exact (find_leader rich.2.1 (w.elim (hw c) (· l))).imp fun _ h _ => h
    · exact ⟨0, fun e => absurd e c⟩
  obtain ⟨l', h⟩ := lead
  exact ⟨l', trivial, y', fun _ => none, fun j => by obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (rich.1 j); rw [hv]; exact av v, .inl ⟨good_rich' hn w rich h, .blank⟩⟩
/-- Somebody has to stay undecided, `z` has only `v`, and whoever has `v` in `y` has it in `z` too. -/
theorem turn_follow (hd : 0 < d) (hn : 0 < n) (nb : ¬ (P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast)) (av : Av (some v) (some v)) (av' : Av (some (!v)) none)
    (one : ∀ q, z q ≠ some (!v)) (too : ∀ q, z q = none → y q ≠ some v) (w : (∃ p, i p ≠ none) ∨ Filled y) (hw : P.first = .cast → (∃ p, i p ≠ none) → y l ≠ none) :
    Turn stamped t x τ x' τ' (fun _ => True) Av l (some P) b y z i none := by
  obtain ⟨y', rich, share, y0⟩ := exists_rich hd hn y (!v) (fun q => z q == none) fun q hq => by rw [Bool.not_not]; exact too q (beq_iff_eq.1 hq)
  have zl : z l = some v ∨ z l = none := value_or_blank (one l)
  have lead : ∃ l', (P.first = .cast → y' l' = y l) ∧ ∀ Q, b = some Q → Q.first = .cast → (if y' l' = some v then some v else none) = z l := by
    by_cases c : P.first = .cast
    · obtain ⟨l', h⟩ := find_leader rich.2.1 (w.elim (hw c) (· l))
      exact ⟨l', fun _ => h, fun Q hQ e => absurd ⟨c, Q, hQ, e⟩ nb⟩
    · rcases zl with e | e
      · obtain ⟨l', h⟩ := rich.2.1 v; exact ⟨l', fun e => absurd e c, fun _ _ _ => by rw [if_pos h, e]⟩
      · exact ⟨0, fun e => absurd e c, fun _ _ _ => by rw [y0, e]; simp⟩
  obtain ⟨l', h1, h2⟩ := lead
  refine ⟨l', trivial, y', fun j => if y' j = some v then some v else none, fun j => ?_, .inl ⟨good_rich' hn w rich h1, ?_⟩⟩
  · rcases vote_cases (rich.1 j) v with e | e <;> simp [e, av, av']
  · cases b with
    | none => exact ⟨0, by simp [y0], fun _ => rfl⟩
    | some Q =>
      by_cases c : Q.first = .cast
      · exact .inr (.inl ⟨c, h2 Q rfl c⟩)
      · refine .inr (.inr ⟨c, .inr (.inr (.inl ⟨rfl, ⟨!v, one⟩, Nat.le_trans share (count_mono fun j hj => ?_)⟩))⟩)
        simp at hj; simp [hj]
/-- `y` has `w` and blanks, and `(w, w)` and `(blank, !w)` are available. -/
theorem turn_two (hd : 0 < d) (hn : 0 < n) (nb : ¬ (P.first = .cast ∧ ∃ Q, b = some Q ∧ Q.first = .cast)) (av : Av (some w) (some w)) (av' : Av none (some (!w)))
    (one : ∀ q, y q ≠ some (!w)) {p q : Fin n} (hp : y p = some w) (hq : y q = none) (too : ∀ q, y q = some w → z q = some w) (hz : ∀ v, u = some v → ∃ q, z q = some v)
    (cl : ∀ Q, b = some Q → Q.first = .cast → ∀ v, u = some v → z l = some v) (more : u = some w → Av none (some w) ∨ ∀ q, z q = some w → y q = some w) :
    Turn stamped t x τ x' τ' (fun _ => True) Av l (some P) b y z i u := by
  obtain ⟨m, ex, -⟩ := sample_single hd hn ⟨!w, one⟩ (fun _ => true) ⟨0, hn⟩ rfl
  have occ : ∀ r, ∃ j, y (m j) = y r := fun r => share_pos hd hn (ex.2 (y r)) ⟨r, rfl⟩
  have good : ∀ l', (P.first = .cast → y (m l') = y l) → LGood stamped t x τ x' τ' l l' (some P) y i fun j => y (m j) := fun l' h => by
    by_cases e : P.first = .cast
    · exact .inr (.inl ⟨e, h e⟩)
    · exact .inr (.inr ⟨e, .inl ex⟩)
  have two : ∀ j, y (m j) = some w ∨ y (m j) = none := fun j => value_or_blank (one _)
  by_cases all : u = some w ∧ Av none (some w)
  · -- Everybody can have `w` in `z'`.
    obtain ⟨rfl, a⟩ := all
    obtain ⟨l', hl⟩ := occ l
    exact ⟨l', trivial, _, fun _ => some w, fun j => by rcases two j with e | e <;> simp [e, av, a], .inl ⟨good l' fun _ => hl, .all hn fun Q hQ e => cl Q hQ e w rfl⟩⟩
  -- Otherwise `z'` is `w` where `y'` is, and `!w` elsewhere.
  by_cases op : ∀ Q, b = some Q → Q.stops = false
  · by_cases uw : u = some w
    · have more := (more uw).resolve_left fun h => all ⟨uw, h⟩
      rw [uw] at hz cl ⊢
      have lead : ∃ l', (P.first = .cast → y (m l') = y l) ∧ ∀ Q, b = some Q → Q.first = .cast → y (m l') = some w := by
        by_cases c : P.first = .cast
        · obtain ⟨l', h⟩ := occ l; exact ⟨l', fun _ => h, fun Q hQ e => absurd ⟨c, Q, hQ, e⟩ nb⟩
        · obtain ⟨l', h⟩ := occ p; exact ⟨l', fun e => absurd e c, fun _ _ _ => h.trans hp⟩
      obtain ⟨l', h1, h2⟩ := lead
      refine ⟨l', trivial, _, fun j => if y (m j) = some w then some w else some (!w), fun j => by rcases two j with e | e <;> simp [e, av, av'],
        .inl ⟨good l' h1, .of_share hd hn (hz w rfl) ?_ (fun _ j => by by_cases e : y (m j) = some w <;> simp [e]) fun Q hQ e => ⟨cl Q hQ e w rfl, if_pos (h2 Q hQ e)⟩⟩⟩
      exact share_mono (ex.2 (some w)) (fun r hr => by simpa using more r (by simpa using hr)) fun j hj => by simp at hj; simp [hj]
    · exact snare_out hd (fun P h => by cases h; exact nb) av av' op
  obtain ⟨Q, rfl, sQ⟩ : ∃ Q, b = some Q ∧ Q.stops = true := by simpa using op
  obtain ⟨l', hl⟩ := occ l
  refine ⟨l', trivial, _, fun j => if y (m j) = some w then some w else some (!w), fun j => by rcases two j with e | e <;> simp [e, av, av'], .inl ⟨good l' fun _ => hl, ?_⟩⟩
  have fill : Filled fun j => if y (m j) = some w then some w else some (!w) := fun j => by dsimp only; split <;> nofun
  cases u with
  | none =>
    refine .inr (.inr ⟨stops_first sQ, .inr (.inl ⟨rfl, sQ, (Bool.forall_bool' w).2 ⟨?_, ?_⟩⟩)⟩)
    · obtain ⟨j, hj⟩ := occ p; exact ⟨j, if_pos (hj.trans hp)⟩
    · obtain ⟨j, hj⟩ := occ q; exact ⟨j, if_neg (by rw [hj, hq]; nofun)⟩
  | some v =>
    refine .of_share hd hn (hz v rfl) ?_ (fun _ => fill) fun Q' h e => by cases h; exact absurd e (stops_first sQ)
    by_cases vw : v = w
    · subst vw
      have more := (more rfl).resolve_left fun h => all ⟨rfl, h⟩
      exact share_mono (ex.2 (some v)) (fun r hr => by simpa using more r (by simpa using hr)) fun j hj => by simp at hj; simp [hj]
    · obtain rfl : v = !w := Bool.eq_not.2 vw
      refine share_mono (ex.2 none) (fun r hr => ?_) fun j hj => by simp at hj; simp [hj]
      rcases value_or_blank (one r) with e | e
      · have := too r e; simp [this] at hr
      · simp [e]
end Machines
