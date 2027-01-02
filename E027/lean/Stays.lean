import StaysCopy
/-! The round that fills two fields, when some large machine stays undecided: the small system keeps up, or decides both ways, or can trap itself. -/
namespace Machines
variable {n d : Nat} {w : Net} {G H : Guard} {a b : Option Path} {x : Fin n → Bool} {x' : Fin (d + 1) → Bool} {s y z i c : Fin n → Vote} {s' : Fin (d + 1) → Vote} {S : Fin n → Fin n → Bool}

/-! ### What a machine makes of the votes it heard -/

/-- From enough `v`'s and no other value, every guard makes `v` and nothing else. -/
theorem Guard.gives_one {h : Bool → Nat} {v : Bool} (o : h (!v) = 0 ∧ G.need * n < d * h v) {u : Vote} : G.gives d n h u ↔ u = some v := by
  have pos : 0 < h v := Nat.pos_of_ne_zero fun z => by simp [z] at o
  have al : ∀ t, G.allows d n h t ↔ t = v := fun t => by
    cases p : G.pred <;> cases v <;> cases t <;> simp_all [Guard.allows] <;> omega
  cases u <;> simp [Guard.gives, al]

/-- From `all` there is no other way to get `v`. -/
theorem Guard.all_gives (p : G.pred = .all) {h : Bool → Nat} {v : Bool} (g : G.gives d n h (some v)) : h (!v) = 0 ∧ G.need * n < d * h v := by
  have ⟨e, o⟩ := g; cases v <;> simp_all

/-- From everybody, with both values and enough votes among them, `any` can make either value and `min` the smaller one, while `all` makes nothing. -/
theorem Guard.gives_two (hd : G.need < d) (mix : Mixed s') (e : G.need < num s' (some false) + num s' (some true)) :
    (G.pred = .any → ∀ v, G.gives d (d + 1) (heard s' fun _ => true) (some v)) ∧ (G.pred = .min → G.gives d (d + 1) (heard s' fun _ => true) (some false)) ∧
      (G.pred = .all → G.gives d (d + 1) (heard s' fun _ => true) none) := by
  have hv : ∀ v, 0 < heard s' (fun _ => true) v := fun v => num_pos.2 (mix v)
  refine ⟨fun p v => ⟨(small hd).2 e, ?_⟩, fun p => ⟨(small hd).2 e, ?_⟩, fun p v al => ?_⟩
  · rw [p]; exact hv v
  · rw [p]; exact hv false
  · have := al.2; rw [p] at this; exact absurd this (Nat.ne_of_gt (hv _))

/-! ### Three rounds of the small system -/

/-- All hear everybody. This keeps every promise. -/
theorem round2_all {f : Bool} (fG : G.fits d f w) {y' z' : Fin (d + 1) → Vote} (h : ∀ j, Pair d (d + 1) G H s' (fun _ => true) (y' j) (z' j)) : round2 d (d + 1) w G H s' y' z' :=
  ⟨fun _ _ => true, ⟨fun c hc _ => by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (fG.2.2.2 c hc).1 (Nat.succ_pos d), fun _ _ _ => rfl⟩, h⟩

/-- Nothing is promised and all hear nobody. Then nobody writes anything. -/
theorem round2_silent (free : w.hear = none) : round2 d (d + 1) w G H s' (fun _ => none) (fun _ => none) := by
  have h : ∀ (K : Guard) v, ¬ K.allows d (d + 1) (heard s' fun _ => false) v := fun K v al => by
    have e : ∀ v, heard s' (fun _ => false) v = 0 := fun v => count_zero.2 fun _ => rfl
    have := al.1; simp [e] at this
  exact ⟨fun _ _ => false, ⟨by simp [free], fun _ _ _ => rfl⟩, fun _ => ⟨h G, h H⟩⟩

/-- `all` next to a looser `any`, from a rich field: the small system can write any votes that occur in `y`. Who writes nothing hears everybody and decides what it likes, who writes `v` hears only the `v`'s and decides `v`. -/
theorem round2_split (hn : 0 < n) (fG : G.fits d false w) (fH : H.fits d false w) (pG : G.pred = .all) (pH : H.pred = .any) (l : H.need ≤ G.need) (rich : Rich s s') (r : round d n w G s y)
    {y' : Fin (d + 1) → Vote} {u : Fin (d + 1) → Bool} (occ : ∀ j, ∃ q, y q = y' j) (agree : ∀ j, y' j = none ∨ y' j = some (u j)) : round2 d (d + 1) w G H s' y' (full u) := by
  obtain ⟨S, ok, h⟩ := r
  have hG := fG.1; have hH := fH.1
  -- Whom to hear in order to write `v`: everybody if `v` is blank, otherwise those who hold `v`.
  let T (v : Vote) (q : Fin (d + 1)) : Bool := v == none || s' q == v
  have one : ∀ j, G.need < count (T (y' j)) ∧ Pair d (d + 1) G H s' (T (y' j)) (y' j) (some (u j)) := fun j => by
    rcases agree j with e | e <;> rw [e]
    · have all : count (T none) = d + 1 := count_true _
      have votes := num_sum s'; rw [num_zero.2 rich.1] at votes
      exact ⟨by omega, (G.gives_two hG rich.2.1 (by omega)).2.2 pG, (H.gives_two hH rich.2.1 (by omega)).1 pH _⟩
    · have k : G.need < num s' (some (u j)) := by
        obtain ⟨q, hq⟩ := occ j
        have g := h q; rw [hq, e] at g
        exact Nat.lt_of_lt_of_le ((lt_slot hn).2 (G.all_gives pG g).2) (Nat.le_trans (slot_mono (heard_le ..)) (rich.2.2 _))
      have h1 : heard s' (T (some (u j))) (u j) = num s' (some (u j)) := count_congr fun q => Bool.and_self _
      have h0 : heard s' (T (some (u j))) (!u j) = 0 := count_zero.2 fun q => by simp +contextual [T]
      exact ⟨k, (G.gives_one ⟨h0, (small hG).2 (h1 ▸ k)⟩).2 rfl, (H.gives_one ⟨h0, (small hH).2 (h1 ▸ Nat.lt_of_le_of_lt l k)⟩).2 rfl⟩
  have same : w.same = true → ∀ j k v, y' j = some v → y' k = some v := fun sm j k v e => by
    obtain ⟨q, hq⟩ := occ j; obtain ⟨r, hr⟩ := occ k
    have g := h q; rw [hq, e, ok.2 sm q r] at g
    exact hr ▸ (G.gives_one (G.all_gives pG g)).1 (h r)
  refine ⟨fun j => T (y' j), ⟨fun c hc j => (small (fG.2.2.2 c hc).1).2 (Nat.lt_of_le_of_lt ?_ (one j).1), fun sm j k => congrArg T (Option.ext fun v => ⟨same sm j k v, same sm k j v⟩)⟩, fun j => (one j).2⟩
  have need : G.need ≠ 0 := fun e => by have := fG.2.1 e; simp [pG] at this
  have := (fG.2.2.2 c hc).2; omega

/-! ### Good fields for the input side -/

/-- There is always a good field with both values and no blanks. -/
theorem exists_good_full (hd : 0 < d) (hn : 0 < n) (a : Option Path) (x : Fin n → Bool) (x' : Fin (d + 1) → Bool) (y : Fin n → Vote) :
    ∃ u : Fin (d + 1) → Bool, Mixed (full u) ∧ Good a x x' y (full u) := by
  obtain ⟨u, fit, mix, _⟩ := exists_fit hd hn (next x y) true
  refine ⟨u, mix, ?_⟩
  cases a with
  | none => exact fit
  | some P => exact .inl ⟨nofun, mix, fun v => Nat.le_trans (slot_mono (count_mono fun q hq => by simp [full, next, beq_iff_eq.1 hq])) (fit (some v))⟩

/-- A field with at most one value can be copied so that the result is good. Machine 0 can copy a blank, or anything if nobody is blank. -/
theorem exists_good_single (hd : 0 < d) (hn : 0 < n) (fit : Fits (full x) (full x')) (si : Single y) (a : Option Path) {q : Fin n} (hq : y q = none ∨ Filled y) :
    ∃ m : Fin (d + 1) → Fin n, Good a x x' y (fun j => y (m j)) ∧ y (m 0) = y q := by
  cases a with
  | none =>
    obtain ⟨m, f, _, _, h0⟩ := sample_keep hd hn fit y (fun p => y p == y q) q (by simp)
    exact ⟨m, f, by simpa using h0 (hq.imp_left fun e => ⟨q, by simp, e⟩)⟩
  | some P =>
    obtain ⟨m, _, share, _, h0⟩ := sample_two hd hn (fun p => some (y p == none)) (fun _ => true) q rfl nofun
    obtain ⟨v, hv⟩ := si
    refine ⟨m, .inr ⟨.inr ⟨v, hv⟩, fun u => ?_⟩, congrArg y h0⟩
    by_cases hu : u = some v
    · rw [num_zero.2 fun q => hu ▸ hv q, slot_zero hn]; exact Nat.zero_le _
    · have e : ∀ p, (y p == u) = (some (y p == none) == some (u == none)) := fun p => by
        have := hv p; rcases h : y p with _ | _ | _ <;> rcases u with _ | _ | _ <;> cases v <;> simp_all
      simpa only [num, e] using share (u == none)

/-! ### The joint round -/

/-- If `G` is `any`, hearing everybody lets the small system write what it likes as `y'`. With the other guard it then decides both ways or not at all. -/
theorem stays_any (hd : 0 < d) (hn : 0 < n) {f : Bool} (fG : G.fits d f w) (fH : H.fits d f w) (pG : G.pred = .any) (pH : H.pred = .any ∨ H.pred = .all) (mix : Mixed s')
    (e : G.need < num s' (some false) + num s' (some true) ∧ H.need < num s' (some false) + num s' (some true)) (a : Option Path) : Handles w G H a x x' y z s' := by
  obtain ⟨u, mu, good⟩ := exists_good_full hd hn a x x' y
  have g := (G.gives_two fG.1 mix e.1).1 pG
  have k := H.gives_two fH.1 mix e.2
  rcases pH with pH | pH
  · exact .inl ⟨_, _, round2_all fG fun j => ⟨g (u j), k.1 pH (u j)⟩, good, .inl mu⟩
  · exact .inl ⟨_, _, round2_all fG fun j => ⟨g (u j), k.2.2 pH⟩, good, .inr (.inl fun _ => rfl)⟩

/-- The corner, where copying can fail: all hear the same few votes, and one of the two fields stays blank. -/
theorem stays_corner (hd : 0 < d) (hn : 0 < n) {f : Bool} (fG : G.fits d f w) (fH : H.fits d f w) (ex : Exact s s') (ok : Net.ok d n w S)
    (h : ∀ p, Pair d n G H s (S p) (y p) (z p)) (fit : Fits (full x) (full x')) (a : Option Path) {r : Fin n} (co : Corner d n w G H s (S r)) : Handles w G H a x x' y z s' := by
  obtain ⟨same, free, hv, one, needs⟩ := co
  have mix : Mixed s' := fun v => num_pos.1 (Nat.lt_of_lt_of_le ((slot_pos hn hd).2 (Nat.lt_of_lt_of_le (hv v) (heard_le s _ v))) (ex.2 _))
  have e : G.need < num s' (some false) + num s' (some true) ∧ H.need < num s' (some false) + num s' (some true) := by
    have := num_pos.2 (mix false); have := num_pos.2 (mix true); omega
  rcases needs with ⟨g, k⟩ | ⟨g, k⟩
  · have pG := fG.2.1 g
    match pH : H.pred with
    | .any | .all => exact stays_any hd hn fG fH pG (by simp [pH]) mix e a
    | .most => simp [Guard.need, pH] at k; omega
    | .min =>
      -- The trap. Who hears everybody can write true and decide false, who hears a single true writes true and decides nothing.
      have trap : round2 d (d + 1) w G H s' (fun _ => some true) (fun _ => some false) := round2_all fG fun _ => ⟨(G.gives_two fG.1 mix e.1).1 pG _, (H.gives_two fH.1 mix e.2).2.1 pH⟩
      have rest : round2 d (d + 1) w G H s' (fun _ => some true) (fun _ => none) := by
        obtain ⟨T, hT, _⟩ := hear s' ⟨0, 1, 0⟩ (Nat.zero_le _) (num_pos.2 (mix true)) (Nat.zero_le _)
        refine ⟨fun _ => T, ⟨by simp [free], fun _ _ _ => rfl⟩, fun _ => ?_⟩
        rw [hT]; exact ⟨(G.gives_one ⟨rfl, by simp [g, hd]⟩).2 rfl, fun v al => by have := (small fH.1).1 al.1; simp [k] at this⟩
      refine .inr ⟨true, _, _, trap, rest, .inr (.inl fun _ => rfl), fun _ => .inl rfl, fun _ _ => rfl, ?_⟩
      rw [num_const]; exact Nat.le_succ_of_le (slot_le hn (by have := num_sum y; omega))
  · -- Nobody wrote anything into `y`, and the small system can do the same by hearing nobody.
    obtain rfl : y = fun _ => none := funext fun p => Option.eq_none_iff_forall_ne_some.2 fun v e => by
      have al := (h p).1; rw [e, ok.2 same p r] at al
      have := (lt_slot hn).2 al.1; omega
    obtain ⟨m, good, _⟩ := exists_good_single hd hn fit (y := fun _ => none) ⟨true, nofun⟩ a (q := r) (.inl rfl)
    exact .inl ⟨_, _, round2_silent free, good, .inr (.inl fun _ => rfl)⟩

/-- From a rich field. Then the guards are `any` or `all`, and `copy_all` covers the case where both are `all`. -/
theorem stays_rich (hd : 0 < d) (hn : 0 < n) (fG : G.fits d false w) (fH : H.fits d false w) (le : G.le H ∨ H.le G) (na : G.pred ≠ .all ∨ H.pred ≠ .all) (rich : Rich s s') (ok : Net.ok d n w S)
    (h : ∀ p, Pair d n G H s (S p) (y p) (z p)) (fit : Fits (full x) (full x')) (a : Option Path) : Handles w G H a x x' y z s' := by
  have either : ∀ {K : Guard}, K.fits d false w → K.pred = .any ∨ K.pred = .all := fun {K} f => by
    have := f.2.2.1; cases p : K.pred <;> simp_all
  rcases either fG with pG | pG
  · have votes := num_sum s'; rw [num_zero.2 rich.1] at votes
    exact stays_any hd hn fG fH pG (either fH) rich.2.1 (by have := fG.1; have := fH.1; omega) a
  have pH : H.pred = .any := (either fH).resolve_right (na.resolve_left (not_not_intro pG))
  have le : H.le G := le.resolve_left fun l => by have := l.2; simp_all
  have split {y' u} := round2_split (y' := y') (u := u) hn fG fH pG pH le.1 rich ⟨S, ok, fun p => (h p).1⟩
  by_cases my : Mixed y
  · obtain ⟨u, mu, good⟩ := exists_good_full hd hn a x x' y
    exact .inl ⟨_, _, split (fun j => my (u j)) fun j => .inr rfl, good, .inl mu⟩
  obtain ⟨v, hv⟩ : Single y := (Classical.not_forall.1 my).imp fun _ h q e => h ⟨q, e⟩
  have other : ∀ q, y q = none ∨ y q = some (!v) := fun q => by
    have := hv q; rcases e : y q with _ | _ | _ <;> cases v <;> simp_all
  by_cases bl : ∃ q, y q = none
  · -- Machine 0 writes nothing and decides `v`, all others decide `!v`.
    obtain ⟨q, hq⟩ := bl
    obtain ⟨m, good, h0⟩ := exists_good_single hd hn fit ⟨v, hv⟩ a (.inl hq)
    refine .inl ⟨_, full fun j => if j = 0 then v else !v, split (fun j => ⟨m j, rfl⟩) fun j => ?_, good, .inl fun t => ?_⟩
    · by_cases e : j = 0
      · exact .inl (by rw [e, h0, hq])
      · simpa [e] using other (m j)
    · by_cases e : t = v
      · exact ⟨0, by simp [full, e]⟩
      · exact ⟨⟨1, by omega⟩, by simp [full, Fin.ext_iff, Bool.eq_not_of_ne e]⟩
  · -- All wrote `!v`, so they heard only `!v`'s and decided `!v` as well.
    have hz : ∀ p, z p = some (!v) := fun p => by
      have ⟨g, k⟩ := h p; rw [(other p).resolve_left fun e => bl ⟨p, e⟩] at g
      have ⟨h0, e⟩ := G.all_gives pG g
      exact (H.gives_one ⟨h0, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n le.1) e⟩).1 k
    obtain ⟨m, good, _⟩ := exists_good_single hd hn fit ⟨v, hv⟩ a (q := ⟨0, hn⟩) (.inr fun q e => bl ⟨q, e⟩)
    refine .inl ⟨_, full fun _ => !v, split (fun j => ⟨m j, rfl⟩) fun j => other (m j), good, .inr (.inr ⟨⟨v, by simp [hz]⟩, ?_, by simp [hz]⟩)⟩
    rw [num_zero.2 (by simp [hz]), slot_zero hn]; exact Nat.zero_le _

/-! ### The rest of the phase -/

/-- If all have `v` after the joint round, all can end with `v`. -/
theorem tail_const (fa : ∀ P, a = some P → P.fits d false) (v : Bool) : tail d (d + 1) a (fun _ => some v) (fun _ => some v) := by
  cases a with
  | none => rfl
  | some P => exact P.const (fa P rfl) v

/-- What `Handles` says about the joint round carries over to the end of the phase. -/
theorem Handles.escapes (hd : 0 < d) (hn : 0 < n) (fa : ∀ P, a = some P → P.fits d false) (fb : ∀ P, b = some P → P.fits d false) (fit : Fits (full x) (full x'))
    (ra : tail d n a y i) (rb : tail d n b z c) {p : Fin n} (hp : c p = none) (hs : Handles w G H a x x' y z s') :
    Escapes (fun i' c' => ∃ y' z', round2 d (d + 1) w G H s' y' z' ∧ tail d (d + 1) a y' i' ∧ tail d (d + 1) b z' c') (next x i) x' := by
  -- Either way there is a quiet `z'`, next to new inputs that keep up or are all `v`.
  obtain ⟨y', z', i', r, quiet, hi, inputs⟩ : ∃ y' z' i', round2 d (d + 1) w G H s' y' z' ∧ Quiet z z' ∧ tail d (d + 1) a y' i' ∧
      (Fits (full (next x i)) (full (next x' i')) ∨ ∃ v, round2 d (d + 1) w G H s' (fun _ => some v) (fun _ => some (!v)) ∧ ∀ j, next x' i' j = v) := by
    rcases hs with ⟨y', z', r, good, quiet⟩ | ⟨v, y', z', trap, r, quiet, vs, all, enough⟩
    · obtain ⟨i', hi, fi⟩ := Good.done hd hn fa fit ra good
      exact ⟨y', z', i', r, quiet, hi, .inl fi⟩
    · cases a with
      | none => exact ⟨y', z', y', r, quiet, rfl, .inr ⟨v, trap, fun j => by rw [next, all rfl j]; rfl⟩⟩
      | some Q =>
        rcases Q.fire_or_rest hd hn (fa Q rfl) ra vs enough with fire | ⟨rest, nobody⟩
        · exact ⟨y', z', _, r, quiet, fire, .inr ⟨v, trap, fun _ => rfl⟩⟩
        · exact ⟨y', z', _, r, quiet, rest, .inl (by rw [funext nobody]; exact fit)⟩
  obtain ⟨c', hc, mix | c0⟩ := Quiet.done hd hn fb rb hp quiet
  · exact .inr (.inl ⟨i', c', ⟨y', z', r, hi, hc⟩, mix⟩)
  rcases inputs with fi | ⟨v, trap, all⟩
  · exact .inl ⟨i', c', ⟨y', z', r, hi, hc⟩, fi, c0⟩
  · exact .inr (.inr ⟨v, ⟨_, _, ⟨_, _, trap, tail_const fa v, tail_const fb (!v)⟩, fun _ => rfl, 0, rfl⟩, i', c', ⟨y', z', r, hi, hc⟩, all, c0⟩)

/-- **The joint round and all that follows it, when some large machine stays undecided.** -/
theorem fork_stays (hd : 0 < d) (hn : 0 < n) {f : Bool} (fG : G.fits d f w) (fH : H.fits d f w) (le : G.le H ∨ H.le G) (fa : ∀ P, a = some P → P.fits d false) (fb : ∀ P, b = some P → P.fits d false)
    (hf : f = true → Exact s s') (st : Start s s') (fit : Fits (full x) (full x')) (r : round2 d n w G H s y z) (ra : tail d n a y i) (rb : tail d n b z c) {p : Fin n} (hp : c p = none) :
    Escapes (fun i' c' => ∃ y' z', round2 d (d + 1) w G H s' y' z' ∧ tail d (d + 1) a y' i' ∧ tail d (d + 1) b z' c') (next x i) x' := by
  obtain ⟨S, ok, h⟩ := r
  refine Handles.escapes hd hn fa fb fit ra rb hp ?_
  by_cases ex : Exact s s'
  · by_cases co : ∃ r, Corner d n w G H s (S r)
    · exact stays_corner hd hn fG fH ex ok h fit a co.choose_spec
    · exact stays_copies hd hn le (copy hd hn fG fH le ex ok (not_exists.1 co)) h fit a
  · have rich := st.resolve_right ex
    obtain rfl : f = false := Bool.eq_false_iff.2 (mt hf ex)
    by_cases al : G.pred = .all ∧ H.pred = .all
    · exact stays_copies hd hn le (copy_all hd hn fG fH al.1 al.2 rich ok) h fit a
    · exact stays_rich hd hn fG fH le (Classical.not_and_iff_not_or_not.1 al) rich ok h fit a
end Machines
