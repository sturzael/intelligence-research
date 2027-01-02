import Ends
/-! The round that fills two fields, when some large machine stays undecided: the small system keeps up, or decides both ways, or can trap itself.
Here for the case that everything can be copied. -/
namespace Machines
variable {n d : Nat} {w : Net} {G H : Guard} {a b : Option Path} {x : Fin n → Bool} {x' : Fin (d + 1) → Bool} {s y z i c : Fin n → Vote} {s' : Fin (d + 1) → Vote} {S : Fin n → Fin n → Bool}

/-! ### Values and blanks -/

/-- A vote other than `!v` is `v` or blank. -/
theorem value_or_blank {u : Vote} {v : Bool} (h : u ≠ some (!v)) : u = some v ∨ u = none := by
  rcases u with _ | _ | _ <;> cases v <;> simp_all

/-- A field has both values or at most one. -/
theorem mixed_or_single (y : Fin n → Vote) : Mixed y ∨ Single y := by
  simp [Single, Classical.or_iff_not_imp_left, Mixed]

/-- Zeros and ones together are all votes but the blanks. -/
theorem num_votes (y : Fin n → Vote) : num y (some false) + num y (some true) = count fun q => (y q).isSome := by
  have := num_sum y; have := count_not fun q => (y q).isSome
  have : num y none = count fun q => !(y q).isSome := count_congr fun q => by cases y q <;> rfl
  omega

/-- What occurs in a large field also occurs in a small field that has its share of it. -/
theorem occurs_of_share (hd : 0 < d) (hn : 0 < n) {u : Vote} {y' : Fin (d + 1) → Vote} (share : slot d n (num y u) ≤ num y' u) {q : Fin n} (hq : y q = u) :
    ∃ j, y' j = u := num_pos.1 (Nat.lt_of_lt_of_le ((slot_pos hn hd).2 (num_pos.2 ⟨q, hq⟩)) share)

/-- A good start has its share of each value. -/
theorem Start.share {y' : Fin (d + 1) → Vote} (st : Start y y') (v : Bool) : slot d n (num y (some v)) ≤ num y' (some v) := st.elim (·.2.2 v) (·.2 (some v))

/-! ### What can be copied -/

/-- Where the stricter guard writes `v`, both may write `v`. -/
theorem Pair.both_write {T : Fin n → Bool} {u u' : Vote} {v : Bool} (h : Pair d n G H s T u u') (strict : (H.le G ∧ u = some v) ∨ (G.le H ∧ u' = some v)) :
    Pair d n G H s T (some v) (some v) := by
  rcases strict with ⟨le, rfl⟩ | ⟨le, rfl⟩
  · exact ⟨h.1, le.allows h.1⟩
  · exact ⟨le.allows h.2, h.2⟩

/-- Where the looser guard writes nothing, neither does the stricter one. -/
theorem Pair.both_blank {T : Fin n → Bool} {u u' : Vote} (h : Pair d n G H s T u u') (loose : (G.le H ∧ u = none) ∨ (H.le G ∧ u' = none)) : u = none ∧ u' = none := by
  rcases loose with ⟨le, rfl⟩ | ⟨le, rfl⟩
  · cases u' with
    | none => exact ⟨rfl, rfl⟩
    | some v => exact absurd (le.allows h.2) (h.1 v)
  · cases u with
    | none => exact ⟨rfl, rfl⟩
    | some v => exact absurd (le.allows h.1) (h.2 v)

/-- Each small machine may take any pair of votes that some large machine could have taken. -/
theorem Copies.pairs (cp : Copies w G H s S s') {y' z' : Fin (d + 1) → Vote} (h : ∀ j, ∃ r, Pair d n G H s (S r) (y' j) (z' j)) :
    round2 d (d + 1) w G H s' y' z' := cp _ y' z' fun j => (h j).choose_spec

/-- If each value `v` can be copied together with `f v`, then so can each field without blanks. -/
theorem Copies.filled (cp : Copies w G H s S s') {y' : Fin (d + 1) → Vote} (fill : Filled y') (f : Vote → Vote) (h : ∀ v, ∃ r, Pair d n G H s (S r) (some v) (f (some v))) :
    round2 d (d + 1) w G H s' y' fun j => f (y' j) :=
  cp.pairs fun j => by obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 (fill j); rw [e]; exact h v

/-! ### Keeping up with the inputs -/

/-- Some good `y'` has both values and no blanks. -/
theorem good_mixed (hd : 0 < d) (hn : 0 < n) (a : Option Path) : ∃ y' : Fin (d + 1) → Vote, Good a x x' y y' ∧ Filled y' ∧ Mixed y' := by
  cases a with
  | none => obtain ⟨c, good, mix, -⟩ := exists_fit hd hn (next x y) true; exact ⟨full c, good, nofun, mix⟩
  | some P => obtain ⟨y', rich, -⟩ := exists_rich hd hn y true (fun _ => false) nofun; exact ⟨y', .inl rich, rich.1, rich.2.1⟩

/-- Small machines can keep up by copying large ones, unless `y` has both values and is sent on. Any group `A` can get its share.
If a member of `A` writes nothing, or if all write, then machine 0 can copy a member of `A`. -/
theorem good_copy (hd : 0 < d) (hn : 0 < n) (fit : Fits (full x) (full x')) (sy : a = none ∨ Single y) (A : Fin n → Bool) {q : Fin n} (hq : A q = true)
    (hy : (∃ r, A r = true ∧ y r = none) ∨ ∀ r, y r ≠ none) :
    ∃ m : Fin (d + 1) → Fin n, Good a x x' y (fun j => y (m j)) ∧ slot d n (count A) ≤ count (fun j => A (m j)) ∧ A (m 0) = true := by
  cases a with
  | none =>
    obtain ⟨m, good, share, -, zero⟩ := sample_keep hd hn fit y A q hq
    exact ⟨m, good, share, zero hy⟩
  | some P =>
    obtain ⟨v, one⟩ := sy.resolve_left nofun
    -- Two classes of machines: those that write something, and those that do not.
    obtain ⟨m, -, classes, share, zero⟩ := sample_two hd hn (fun q => some (y q).isSome) A q hq nofun
    refine ⟨m, .inr ⟨.inr ⟨v, one⟩, fun u => ?_⟩, share, zero ▸ hq⟩
    by_cases hu : u = some v
    · rw [hu, num_zero.2 one, slot_zero hn]; exact Nat.zero_le _
    · have e : ∀ q, (y q == u) = (some (y q).isSome == some u.isSome) := fun q => by
        have := one q; revert this hu; rcases y q with _ | _ | _ <;> rcases u with _ | _ | _ <;> cases v <;> decide
      simpa only [num, e] using classes u.isSome

/-- The same for the blanks in `z`, if there are any. -/
theorem good_copy_blanks (hd : 0 < d) (hn : 0 < n) (fit : Fits (full x) (full x')) (sy : a = none ∨ Single y) (z : Fin n → Vote)
    (hz : (∃ q, z q = none) → (∃ r, y r = none ∧ z r = none) ∨ ∀ r, y r ≠ none) :
    ∃ m : Fin (d + 1) → Fin n, Good a x x' y (fun j => y (m j)) ∧ slot d n (num z none) ≤ num (fun j => z (m j)) none ∧ ((∃ q, z q = none) → z (m 0) = none) := by
  by_cases e : ∃ q, z q = none
  · have ⟨q, hq⟩ := e
    obtain ⟨m, good, share, zero⟩ := good_copy hd hn fit sy (fun q => z q == none) (q := q) (by simp [hq]) (by simpa [and_comm] using hz e)
    exact ⟨m, good, share, fun _ => by simpa using zero⟩
  · obtain ⟨m, good, -⟩ := good_copy hd hn fit sy (fun _ => true) (q := ⟨0, hn⟩) rfl (by simpa using Classical.em (∃ r, y r = none))
    exact ⟨m, good, by rw [num_zero.2 fun q hq => e ⟨q, hq⟩, slot_zero hn]; exact Nat.zero_le _, fun h => absurd h e⟩

/-- If `y` has both `v`'s and blanks, but nothing else, then some good copy of it has both too. -/
theorem good_copy_two (hd : 0 < d) (hn : 0 < n) (fit : Fits (full x) (full x')) (a : Option Path) {v : Bool} (one : ∀ q, y q ≠ some (!v))
    {p q : Fin n} (hp : y p = some v) (hq : y q = none) :
    ∃ m : Fin (d + 1) → Fin n, Good a x x' y (fun j => y (m j)) ∧ (∃ j, y (m j) = some v) ∧ ∃ j, y (m j) = none := by
  obtain ⟨m, good, -, zero⟩ := good_copy_blanks (a := a) hd hn fit (.inr ⟨_, one⟩) y fun _ => .inl ⟨q, hq, hq⟩
  by_cases e : ∃ j, y (m j) = some v
  · exact ⟨m, good, e, 0, zero ⟨q, hq⟩⟩
  cases a with
  | some P => exact absurd (occurs_of_share hd hn (Start.share good v) hp) e
  | none =>
    -- Nobody writes anything, so the old inputs fit as they are. Some machine `j` has the old input `v` and may just as well write it.
    have silent : (fun j => y (m j)) = fun _ => none := funext fun j => (value_or_blank (one (m j))).resolve_left fun h => e ⟨j, h⟩
    rw [silent] at good
    obtain ⟨j, hj⟩ := occurs_of_share hd hn (good (some v)) (q := p) (by simp [full, next, hp])
    obtain ⟨i, hi⟩ : ∃ i, i ≠ j := if h : j = 0 then ⟨Fin.last d, h ▸ Fin.ne_of_val_ne (Nat.ne_of_gt hd)⟩ else ⟨0, Ne.symm h⟩
    have same : next x' (fun k => y (if k = j then p else q)) = x' := funext fun k => by by_cases k = j <;> simp_all [next, full]
    exact ⟨fun k => if k = j then p else q, by rw [Good, same]; exact good, ⟨j, by simp [hp]⟩, i, by simp [hi, hq]⟩

/-! ### The cases
Large machine `p` writes `y p` and `z p`, and whatever a large machine can write can be copied. -/
section
variable (hd : 0 < d) (hn : 0 < n) (cp : Copies w G H s S s') (h : ∀ p, Pair d n G H s (S p) (y p) (z p))
include hd hn cp h

/-- Case 1: both values can be copied into both fields at once. Then one field serves as `y'` and as `z'`. -/
theorem Copies.stays_twice (a : Option Path) (strict : (H.le G ∧ Mixed y) ∨ (G.le H ∧ Mixed z)) : Handles w G H a x x' y z s' := by
  obtain ⟨y', good, fill, mix⟩ := good_mixed hd hn a
  refine .inl ⟨y', y', cp.filled fill id fun v => ?_, good, .inl mix⟩
  rcases strict with ⟨le, my⟩ | ⟨le, mz⟩
  · exact (my v).imp fun q hq => (h q).both_write (.inl ⟨le, hq⟩)
  · exact (mz v).imp fun q hq => (h q).both_write (.inr ⟨le, hq⟩)

/-- Case 2: `z` has at most one value, and so has `y` unless it is the new input itself. Then copying whole machines keeps up with both. -/
theorem Copies.stays_single (fit : Fits (full x) (full x')) (le : G.le H ∨ H.le G) (sy : a = none ∨ Single y) (sz : Single z) : Handles w G H a x x' y z s' := by
  obtain ⟨m, good, share, zero⟩ := good_copy_blanks hd hn fit sy z fun ⟨q, hq⟩ => by
    rcases le with le | le
    · exact (Classical.exists_or_forall_not fun r => y r = none).imp_left fun ⟨r, hr⟩ => ⟨r, (h r).both_blank (.inl ⟨le, hr⟩)⟩
    · exact .inl ⟨q, (h q).both_blank (.inr ⟨le, hq⟩)⟩
  exact .inl ⟨_, _, cp m _ _ fun j => h (m j), good, .inr (.inr ⟨sz, share, zero⟩)⟩

/-- Case 3: `z` has both values, `y` has no `!v`. A machine that writes `v` and `!v` gives a trap. Without one, `z'` can have both values. -/
theorem Copies.stays_mixed (fit : Fits (full x) (full x')) (le : H.le G) (a : Option Path) {v : Bool} (one : ∀ q, y q ≠ some (!v)) (mz : Mixed z) :
    Handles w G H a x x' y z s' := by
  obtain ⟨c, -, mix, -⟩ := exists_fit hd hn x true -- any field with both values
  by_cases t : ∃ r, y r = some v ∧ z r = some (!v)
  · obtain ⟨r, hy, hz⟩ := t
    have any : ∀ u, ∃ r, Pair d n G H s (S r) (some v) (some u) := (Bool.forall_bool' v).2 ⟨⟨r, (h r).both_write (.inl ⟨le, hy⟩)⟩, r, by simpa [hy, hz] using h r⟩
    exact .inr ⟨v, fun _ => some v, full c, cp.pairs fun _ => any (!v), cp.pairs fun j => any (c j), .inl mix, fun _ => .inl rfl, fun _ _ => rfl,
      by rw [num_votes, num_const]; exact Nat.le_succ_of_le (slot_le hn (count_le _))⟩
  have blank : ∀ q, z q = some (!v) → y q = none := fun q hq => (value_or_blank (one q)).resolve_left fun hv => t ⟨q, hv, hq⟩
  by_cases e : ∃ r, y r = some v
  · obtain ⟨r, hr⟩ := e; obtain ⟨q, hq⟩ := mz (!v)
    obtain ⟨m, good, ⟨j, hj⟩, i, hi⟩ := good_copy_two hd hn fit a one hr (blank q hq)
    refine .inl ⟨_, fun j => if y (m j) = none then some (!v) else some v, cp.pairs fun j => ?_, good, .inl ((Bool.forall_bool' v).2 ⟨⟨j, by simp [hj]⟩, i, by simp [hi]⟩)⟩
    rcases value_or_blank (one (m j)) with e | e
    · exact ⟨r, by simpa [e] using (h r).both_write (.inl ⟨le, hr⟩)⟩
    · exact ⟨q, by simpa [e, hq, blank q hq] using h q⟩
  · have silent : ∀ q, y q = none := fun q => (value_or_blank (one q)).resolve_left fun hv => e ⟨q, hv⟩
    obtain ⟨m, good, -⟩ := good_copy_blanks (a := a) hd hn fit (.inr ⟨_, one⟩) y fun ⟨r, hr⟩ => .inl ⟨r, hr, hr⟩
    refine .inl ⟨_, full c, cp.pairs fun j => ?_, good, .inl mix⟩
    obtain ⟨q, hq⟩ := mz (c j)
    exact ⟨q, by simpa [full, hq, silent] using h q⟩

/-- Case 4 when `z` is blank only where `y` is: a trap. All can write `!u` and `u`, or copy machines but write `!u` instead of every value in `y`. -/
theorem Copies.stays_trap (fit : Fits (full x) (full x')) {P : Path} (my : Mixed y) {u : Bool} (one : ∀ q, z q ≠ some (!u)) (same : ∀ q, z q = none → y q = none) :
    Handles w G H (some P) x x' y z s' := by
  have hz : ∀ q, y q ≠ none → z q = some u := fun q hq => (value_or_blank (one q)).resolve_right (hq ∘ same q)
  obtain ⟨p, hp⟩ := my (!u)
  have pair : Pair d n G H s (S p) (some (!u)) (some u) := by simpa [hp, hz p] using h p
  let t : Fin n → Vote := fun q => (y q).map fun _ => !u -- `y` with `!u` for every value
  obtain ⟨m, good, share, zero⟩ := good_copy_blanks (y := t) (a := some P) hd hn fit (.inr ⟨u, by simp [t]⟩) z fun ⟨q, hq⟩ => .inl ⟨q, by simp [t, same q hq], hq⟩
  refine .inr ⟨!u, fun j => t (m j), fun j => z (m j), cp.pairs fun _ => ⟨p, by simpa using pair⟩, cp.pairs fun j => ?_, .inr (.inr ⟨⟨_, one⟩, share, zero⟩), fun j => ?_, nofun, ?_⟩
  · cases e : y (m j) with
    | none => exact ⟨m j, by simpa [t, e] using h (m j)⟩
    | some b => exact ⟨p, by simpa [t, e, hz (m j)] using pair⟩
  · cases e : y (m j) <;> simp [t, e]
  · rw [num_votes]
    exact Nat.le_trans (slot_mono (count_mono fun q hq => by simpa [t, Option.isSome_iff_exists] using hq)) (Start.share good (!u))

/-- Case 4: `y` has both values and is sent on, `z` has no `!u`. If some machine writes `v` in `y` but nothing in `z`, then `z'` can be blank wherever `y'` is `v`.
Without such a machine there is the trap. -/
theorem Copies.stays_sent (fit : Fits (full x) (full x')) {P : Path} (my : Mixed y) {u : Bool} (one : ∀ q, z q ≠ some (!u)) : Handles w G H (some P) x x' y z s' := by
  by_cases skip : ∃ v r, y r = some v ∧ z r = none
  · obtain ⟨v, r, hv, hz⟩ := skip
    by_cases both : ∃ q, y q = some (!v) ∧ z q = none
    · obtain ⟨q, hq, hz'⟩ := both
      obtain ⟨y', good, fill, -⟩ := good_mixed hd hn (some P)
      exact .inl ⟨y', _, cp.filled fill (fun _ => none) ((Bool.forall_bool' v).2 ⟨⟨r, by simpa [hv, hz] using h r⟩, q, by simpa [hq, hz'] using h q⟩), good, .inr (.inl fun _ => rfl)⟩
    · obtain ⟨y', rich, share, zero⟩ := exists_rich hd hn y v (fun q => z q == none) fun q hq hy => both ⟨q, hy, by simpa using hq⟩
      obtain ⟨q, hq⟩ := my (!v)
      have hz' : z q = some u := (value_or_blank (one q)).resolve_right fun e => both ⟨q, hq, e⟩
      exact .inl ⟨y', _, cp.filled rich.1 (fun e => if e = some v then none else some u) ((Bool.forall_bool' v).2 ⟨⟨r, by simpa [hv, hz] using h r⟩, q, by simpa [hq, hz'] using h q⟩),
        .inl rich, .inr (.inr ⟨⟨_, one⟩, Nat.le_trans share (count_mono fun j hj => by simpa using hj), fun _ => by simp [zero]⟩)⟩
  · exact cp.stays_trap hd hn h fit my one fun q hq => Option.eq_none_iff_forall_ne_some.2 fun v hv => skip ⟨v, q, hv, hq⟩
end

/-- **Where copying works, the small system can handle the joint round.** The four cases above. -/
theorem stays_copies (hd : 0 < d) (hn : 0 < n) (le : G.le H ∨ H.le G) (cp : Copies w G H s S s') (h : ∀ p, Pair d n G H s (S p) (y p) (z p)) (fit : Fits (full x) (full x'))
    (a : Option Path) : Handles w G H a x x' y z s' := by
  rcases mixed_or_single y with my | ⟨v, hy⟩ <;> rcases mixed_or_single z with mz | ⟨u, hz⟩
  · exact cp.stays_twice hd hn h a (le.symm.imp (⟨·, my⟩) (⟨·, mz⟩))
  · rcases le with le | le
    · cases a with
      | none => exact cp.stays_single hd hn h fit (.inl le) (.inl rfl) ⟨u, hz⟩
      | some P => exact cp.stays_sent hd hn h fit my (u := !u) (by simpa using hz)
    · exact cp.stays_twice hd hn h a (.inl ⟨le, my⟩)
  · rcases le with le | le
    · exact cp.stays_twice hd hn h a (.inr ⟨le, mz⟩)
    · exact cp.stays_mixed hd hn h fit le a (v := !v) (by simpa using hy) mz
  · exact cp.stays_single hd hn h fit le (.inr ⟨v, hy⟩) ⟨u, hz⟩
end Machines
