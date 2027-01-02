import Ends
/-! The round that fills two fields, when some large machine decides `v`: the small system can do the same and keep up with the inputs.
In every case it has to find a round with good inputs `y'`, with a `v` in `z'`, and with enough support for that `v`. -/
namespace Machines
variable {n d : Nat} {w : Net} {G H : Guard} {a b : Option Path} {x : Fin n → Bool} {x' : Fin (d + 1) → Bool} {s y z i c : Fin n → Vote} {s' : Fin (d + 1) → Vote} {S : Fin n → Fin n → Bool}

/-! ### Shares and support -/

/-- A vote that is not blank is `v` or `!v`. -/
theorem vote_cases {u : Vote} (h : u ≠ none) (v : Bool) : u = some v ∨ u = some (!v) := by
  rcases u with _ | u
  · exact absurd rfl h
  · cases u <;> cases v <;> simp

/-- A share passes to smaller groups in the large system and to larger ones in the small system. -/
theorem share_mono {P Q : Fin n → Bool} {P' Q' : Fin (d + 1) → Bool} (h : slot d n (count Q) ≤ count Q') (l : ∀ q, P q = true → Q q = true) (r : ∀ j, Q' j = true → P' j = true) :
    slot d n (count P) ≤ count P' := Nat.le_trans (slot_mono (count_mono l)) (Nat.le_trans h (count_mono r))

/-- A vote that occurs in the large system and has its share in the small one occurs there too. -/
theorem share_pos (hd : 0 < d) (hn : 0 < n) {u : Vote} {y' : Fin (d + 1) → Vote} (h : slot d n (num y u) ≤ num y' u) (e : ∃ q, y q = u) : ∃ j, y' j = u :=
  num_pos.1 (Nat.lt_of_lt_of_le ((slot_pos hn hd).2 (num_pos.2 e)) h)

/-- What supports `v` is either just `v` or any vote. -/
theorem supports_cases (b : Option Path) (v : Bool) : supports b v = (· == some v) ∨ supports b v = (· != none) := by
  rcases b with _ | (_ | _)
  · exact .inl rfl
  all_goals unfold supports; dsimp only; split <;> simp

/-- `v` has enough support if it has its own share and, should `!v` occur in the large system, no small machine is blank. -/
theorem support_share (hn : 0 < n) (b : Option Path) {v : Bool} {z' : Fin (d + 1) → Vote} (h : slot d n (num z (some v)) ≤ num z' (some v))
    (f : (∃ q, z q = some (!v)) → Filled z') : slot d n (count fun q => supports b v (z q)) ≤ count fun j => supports b v (z' j) := by
  rcases supports_cases b v with e | e <;> rw [e]
  · exact h
  by_cases m : ∃ q, z q = some (!v)
  · rw [count_congr (P := fun j => z' j != none) (Q := fun _ => true) fun j => by simpa using f m j, count_true]
    exact Nat.le_succ_of_le (slot_le hn (count_le _))
  · exact share_mono h (fun q hq => beq_iff_eq.2 ((vote_cases (bne_iff_ne.1 hq) v).resolve_right fun e => m ⟨q, e⟩)) fun j hj => by simp [beq_iff_eq.1 hj]

/-- It is enough if everybody has `v`. -/
theorem support_all (hn : 0 < n) (b : Option Path) (v : Bool) (z : Fin n → Vote) : slot d n (count fun q => supports b v (z q)) ≤ count fun _ : Fin (d + 1) => supports b v (some v) :=
  support_share hn b (by rw [num_const]; exact Nat.le_succ_of_le (slot_le hn (num_le _ _))) nofun

/-! ### Good inputs -/

/-- A field with at most one value is matched by copying, if the blank machines and the others get their shares. -/
theorem Single.exact (hn : 0 < n) (o : Single y) {m : Fin (d + 1) → Fin n}
    (h : ∀ e, slot d n (num (fun q => some (y q == none)) (some e)) ≤ num (fun j => some (y (m j) == none)) (some e)) : Exact y fun j => y (m j) := by
  refine ⟨.inr o, fun u => ?_⟩; obtain ⟨v, hv⟩ := o
  by_cases e : u = some v
  · rw [num_zero.2 (e ▸ hv), slot_zero hn]; exact Nat.zero_le _
  · have same : ∀ q, (y q == u) = (some (y q == none) == some (u == none)) := fun q => by
      have := hv q; revert this e; rcases y q with _ | a <;> rcases u with _ | b <;> simp <;> cases a <;> cases b <;> cases v <;> simp
    rw [num, num, count_congr same, count_congr fun j => same (m j)]; exact h _

/-- Copying gives good inputs, and any group `A` gets its share. A chosen member of `A` is copied too, but it must not be blank if a path still needs both values. -/
theorem sample_good (hd : 0 < d) (hn : 0 < n) (fit : Fits (full x) (full x')) (a : Option Path) (y : Fin n → Vote) (A : Fin n → Bool) (q : Fin n) (hq : A q = true) (o : Mixed y → a ≠ none → y q ≠ none) :
    ∃ m : Fin (d + 1) → Fin n, Good a x x' y (fun j => y (m j)) ∧ slot d n (count A) ≤ count (fun j => A (m j)) ∧ ∃ j, m j = q := by
  rcases a with _ | P
  · obtain ⟨m, g, c, e, _⟩ := sample_keep hd hn fit y A q hq; exact ⟨m, g, c, e⟩
  by_cases mx : Mixed y
  · obtain ⟨m, f, k, c, e⟩ := sample_two hd hn y A q hq (o mx nofun)
    exact ⟨m, .inl ⟨f, fun u => share_pos hd hn (k u) (mx u), k⟩, c, 0, e⟩
  · obtain ⟨v, hv⟩ := Classical.not_forall.1 mx
    obtain ⟨m, _, k, c, e⟩ := sample_two hd hn (fun q => some (y q == none)) A q hq nofun
    exact ⟨m, .inr (Single.exact hn ⟨v, not_exists.1 hv⟩ k), c, 0, e⟩

/-- There are always good inputs without blanks, with enough `v`'s among them. -/
theorem exists_filled_good (hd : 0 < d) (hn : 0 < n) (a : Option Path) (x : Fin n → Bool) (x' : Fin (d + 1) → Bool) (y : Fin n → Vote) (v : Bool) :
    ∃ y' : Fin (d + 1) → Vote, Filled y' ∧ Good a x x' y y' ∧ slot d n (num y (some v)) ≤ num y' (some v) := by
  rcases a with _ | P
  · obtain ⟨g, fit, _⟩ := exists_fit hd hn (next x y) v
    exact ⟨full g, nofun, fit, share_mono (fit (some v)) (fun r hr => by simp [full, next, beq_iff_eq.1 hr]) fun _ => id⟩
  · obtain ⟨y', rich, _⟩ := exists_rich hd hn y v (fun _ => false) nofun; exact ⟨y', rich.1, .inl rich, rich.2.2 v⟩

/-! ### Guards -/

/-- After the inputs, guards are `any` or `all`. -/
theorem Guard.fits.any_or_all (f : G.fits d false w) : G.pred = .any ∨ G.pred = .all := by
  have := f.2.2.1; revert this; cases G.pred <;> simp

/-- If the network promises a share, a guard `all` needs exactly that share. -/
theorem Guard.fits.promise (f : G.fits d false w) (p : G.pred = .all) {c : Nat} (hc : w.hear = some c) : G.need = c :=
  (f.2.2.2 c hc).2.resolve_left fun e => by have := f.2.1 e; simp [p] at this

/-- If only `u` is heard, a guard allows `u` if there are enough of them, and nothing else. -/
theorem Guard.allows_only {h : Bool → Nat} {u t : Bool} (no : h (!u) = 0) : G.allows d n h t ↔ t = u ∧ G.need * n < d * h u := by
  have sum : h false + h true = h u := by cases u <;> simp_all
  rw [Guard.allows, sum, and_comm]
  refine and_congr_left fun e => ?_
  have pos : 0 < h u := Nat.pos_of_ne_zero fun z => by simp [z] at e
  cases G.pred <;> cases u <;> cases t <;> simp at no ⊢ <;> omega

/-- `all` leaves no choice. -/
theorem Guard.all_unique (p : G.pred = .all) {h : Bool → Nat} {u t : Vote} (hu : G.gives d n h u) (ht : G.gives d n h t) : t = u := by
  rcases u with _ | u <;> rcases t with _ | t
  · rfl
  · exact absurd ht (hu t)
  · exact absurd hu (ht u)
  · have no := hu.2; rw [p] at no; rw [((Guard.allows_only no).1 ht).1]

/-- Where a large machine takes `u` by `all`, it takes `u` by every looser guard too, and the small system has enough `u`'s for both. -/
theorem follows_all (hn : 0 < n) (share : ∀ v, slot d n (num s (some v)) ≤ num s' (some v)) (p : H.pred = .all) (le : G.le H) {T : Fin n → Bool} {t : Vote} {u : Bool}
    (hG : G.gives d n (heard s T) t) (hH : H.gives d n (heard s T) (some u)) : t = some u ∧ H.need < num s' (some u) := by
  have no := hH.2; rw [p] at no
  refine ⟨?_, Nat.lt_of_lt_of_le ((lt_slot hn).2 ((Guard.allows_only no).1 hH).2) (Nat.le_trans (slot_mono (heard_le s T u)) (share u))⟩
  rcases t with _ | t
  · exact absurd (le.allows hH) (hG u)
  · rw [((Guard.allows_only no).1 hG).1]

/-! ### Two ways to listen to a field with both values and no blanks -/

/-- Who hears only the `u`'s can take `u`, if they are more than the guard needs. -/
theorem gives_only {u : Bool} (h : G.need * n < d * num s (some u)) : G.gives d n (heard s fun q => s q == some u) (some u) := by
  have all : heard s (fun q => s q == some u) u = num s (some u) := count_congr fun q => Bool.and_self _
  exact (Guard.allows_only (count_zero.2 fun q => by by_cases e : s q = some u <;> simp [e])).2 ⟨rfl, all ▸ h⟩

/-- Who hears everybody can take any value by `any`, and nothing by `all`. -/
theorem gives_everybody (fG : G.fits d false w) (f : Filled s') (mx : Mixed s') {u : Vote} (hu : u = none ↔ G.pred = .all) : G.gives d (d + 1) (heard s' fun _ => true) u := by
  have sum := num_sum s'; rw [num_zero.2 f] at sum
  have two : ∀ v, 0 < heard s' (fun _ => true) v := fun v => num_pos.2 (mx v)
  rcases fG.any_or_all with p | p <;> rcases u with _ | u <;> simp [p] at hu
  · exact ⟨(small fG.1).2 (show _ < num s' (some false) + num s' (some true) by have := fG.1; omega), by rw [p]; exact two u⟩
  · exact fun v h => Nat.ne_of_gt (two !v) (by have := h.2; rwa [p] at this)

/-- A round in which machine `j` hears everybody if `t j` is blank, and only the `u`'s if `t j = some u`.
Then there must be enough `u`'s for both guards, and one of these must be `all`, so that the promise of the network is kept. -/
theorem rich_round (fG : G.fits d false w) (fH : H.fits d false w) (f : Filled s') (mx : Mixed s') {y' z' : Fin (d + 1) → Vote} (t : Fin (d + 1) → Vote) (same : w.same = true → ∀ i j, t i = t j)
    (all : ∀ j, t j = none → (y' j = none ↔ G.pred = .all) ∧ (z' j = none ↔ H.pred = .all))
    (only : ∀ j u, t j = some u → y' j = some u ∧ z' j = some u ∧ G.need < num s' (some u) ∧ H.need < num s' (some u) ∧ (G.pred = .all ∨ H.pred = .all)) : round2 d (d + 1) w G H s' y' z' := by
  let T : Vote → Fin (d + 1) → Bool | none => fun _ => true | some u => fun q => s' q == some u
  have key : ∀ j, (∀ c, w.hear = some c → c < count (T (t j))) ∧ Pair d (d + 1) G H s' (T (t j)) (y' j) (z' j) := fun j => by
    rcases e : t j with _ | u
    · refine ⟨fun c hc => ?_, gives_everybody fG f mx (all j e).1, gives_everybody fH f mx (all j e).2⟩
      exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt (fG.2.2.2 c hc).1) (count_true _).symm
    · obtain ⟨hy, hz, g, h, p⟩ := only j u e; rw [hy, hz]
      exact ⟨fun c hc => p.elim (fun p => fG.promise p hc ▸ g) fun p => fH.promise p hc ▸ h, gives_only ((small fG.1).2 g), gives_only ((small fH.1).2 h)⟩
  exact ⟨fun j => T (t j), ⟨fun c hc j => (small (fG.2.2.2 c hc).1).2 ((key j).1 c hc), fun e i j => congrArg T (same e i j)⟩, fun j => (key j).2⟩

/-! ### The round -/

/-- Copying, without naming who copies whom. -/
theorem Copies.round (cp : Copies w G H s S s') {y' z' : Fin (d + 1) → Vote} (h : ∀ j, ∃ q, Pair d n G H s (S q) (y' j) (z' j)) : round2 d (d + 1) w G H s' y' z' :=
  cp (fun j => (h j).choose) y' z' fun j => (h j).choose_spec

/-- Where copying works. -/
theorem wants_copies (hd : 0 < d) (hn : 0 < n) (le : G.le H ∨ H.le G) (cp : Copies w G H s S s') (h : ∀ p, Pair d n G H s (S p) (y p) (z p)) (fit : Fits (full x) (full x'))
    (a b : Option Path) {v : Bool} {q : Fin n} (hq : z q = some v) :
    ∃ y' z', round2 d (d + 1) w G H s' y' z' ∧ Good a x x' y y' ∧ (∃ j, z' j = some v) ∧ slot d n (count fun q => supports b v (z q)) ≤ count (fun j => supports b v (z' j)) := by
  by_cases o : Mixed y → a ≠ none → y q ≠ none
  · obtain ⟨m, g, c, j, rfl⟩ := sample_good hd hn fit a y (fun r => supports b v (z r)) q (by rcases supports_cases b v with e | e <;> simp [e, hq]) o
    exact ⟨_, _, cp m _ _ fun j => h (m j), g, ⟨j, hq⟩, c⟩
  -- Now a path still needs both values, and `q` took `v` by `H` but nothing by `G`. So `H` is the looser guard, and it allows every vote in `y`.
  simp only [Classical.not_imp, Decidable.not_not] at o
  obtain ⟨mx, na, hy⟩ := o; obtain ⟨P, rfl⟩ := Option.ne_none_iff_exists'.1 na
  have le := le.resolve_left fun le => by have := h q; rw [hy, hq] at this; exact this.1 v (le.allows this.2)
  have diag : ∀ {r u}, y r = some u → Pair d n G H s (S r) (some u) (some u) := fun {r u} e => by
    have := (h r).1; rw [e] at this; exact ⟨this, le.allows this⟩
  by_cases e : ∃ r, y r = some (!v) ∧ z r = some v
  · -- Both votes in `y` can go with `v` in `z`, so all take `v`.
    obtain ⟨r, hr, zr⟩ := e; obtain ⟨t, ht⟩ := mx v
    obtain ⟨y', rich, _⟩ := exists_rich hd hn y v (fun _ => false) nofun
    refine ⟨y', fun _ => some v, cp.round fun j => ?_, .inl rich, ⟨0, rfl⟩, support_all hn b v z⟩
    rcases vote_cases (rich.1 j) v with e | e
    · exact ⟨t, e ▸ diag ht⟩
    · exact ⟨r, e ▸ hr ▸ zr ▸ h r⟩
  · -- Nobody took `!v` in `y` and `v` in `z`, so there are enough `v`'s in `y'`, and `z'` can be the same.
    obtain ⟨y', rich, c, e0⟩ := exists_rich hd hn y v (fun r => z r == some v) fun r hr hy => e ⟨r, hy, beq_iff_eq.1 hr⟩
    refine ⟨y', y', cp.round fun j => ?_, .inl rich, ⟨0, e0⟩, support_share hn b c fun _ => rich.1⟩
    rcases vote_cases (rich.1 j) v with e | e <;> obtain ⟨r, hr⟩ := mx _ <;> exact ⟨r, e ▸ diag hr⟩

/-- In the corner only one guard can fire, and here it is `H`. So nothing is written in `y`, and in the small system all hear one machine with `v`. -/
theorem wants_corner (hd : 0 < d) (hn : 0 < n) {f : Bool} (fG : G.fits d f w) (fH : H.fits d f w) (ex : Exact s s') (ok : Net.ok d n w S)
    (h : ∀ p, Pair d n G H s (S p) (y p) (z p)) (fit : Fits (full x) (full x')) (a b : Option Path) {v : Bool} {q r : Fin n} (co : Corner d n w G H s (S r)) (hq : z q = some v) :
    ∃ y' z', round2 d (d + 1) w G H s' y' z' ∧ Good a x x' y y' ∧ (∃ j, z' j = some v) ∧ slot d n (count fun q => supports b v (z q)) ≤ count (fun j => supports b v (z' j)) := by
  obtain ⟨same, free, both, one, needs⟩ := co
  have fires : ∀ {K : Guard} {p u}, K.gives d n (heard s (S p)) (some u) → K.need = 0 := fun {K p u} k => Nat.lt_one_iff.1 (one ▸ (lt_slot hn).2 (ok.2 same p r ▸ k.1))
  have H0 : H.need = 0 := fires (hq ▸ (h q).2)
  have blank : ∀ p, y p = none := fun p => Option.eq_none_iff_forall_ne_some.2 fun u e => by have := fires (e ▸ (h p).1); omega
  have hv := num_pos.2 (share_pos hd hn (ex.2 (some v)) (num_pos.1 (Nat.lt_of_lt_of_le (both v) (heard_le s _ v))))
  obtain ⟨m, g, _⟩ := sample_good hd hn fit a y (fun _ => true) q rfl fun mx => by obtain ⟨r, e⟩ := mx v; simp [blank] at e
  refine ⟨_, fun _ => some v, round2_iff.2 ⟨fun _ => if v then ⟨0, 1, 0⟩ else ⟨1, 0, 0⟩, fun _ => ?_, fun _ _ _ => rfl, fun j => ⟨?_, ?_⟩⟩, g, ⟨0, rfl⟩, support_all hn b v z⟩
  · cases v <;> simp [Tally.ok, free] <;> omega
  · rw [blank]; intro u hu; have := (small fG.1).1 hu.1; cases v <;> simp at this <;> omega
  · cases v <;> simp [Guard.gives, Guard.allows, H0, fH.2.1 H0, hd]

/-- From a rich field. Then the guards are `any` or `all`, and `copy_all` covers the case where both are `all`. -/
theorem wants_rich (hd : 0 < d) (hn : 0 < n) (fG : G.fits d false w) (fH : H.fits d false w) (le : G.le H ∨ H.le G) (na : G.pred ≠ .all ∨ H.pred ≠ .all) (rich : Rich s s') (ok : Net.ok d n w S)
    (h : ∀ p, Pair d n G H s (S p) (y p) (z p)) (fit : Fits (full x) (full x')) (a b : Option Path) {v : Bool} {q : Fin n} (hq : z q = some v) :
    ∃ y' z', round2 d (d + 1) w G H s' y' z' ∧ Good a x x' y y' ∧ (∃ j, z' j = some v) ∧ slot d n (count fun q => supports b v (z q)) ≤ count (fun j => supports b v (z' j)) := by
  obtain ⟨f, mx, share⟩ := rich
  rcases fG.any_or_all with pG | pG <;> rcases fH.any_or_all with pH | pH
  · -- Both `any`: all hear everybody and take `v`.
    obtain ⟨y', fy, gy, _⟩ := exists_filled_good hd hn a x x' y v
    exact ⟨y', fun _ => some v, rich_round fG fH f mx (fun _ => none) (fun _ _ _ => rfl) (fun j _ => by simp [pG, pH, fy j]) nofun, gy, ⟨0, rfl⟩, support_all hn b v z⟩
  · -- `any`, then `all`: whoever takes a value in `z` takes the same in `y`. So fill `y'`, and take the same in `z'` where enough machines sent it.
    have le := le.resolve_right (by simp [Guard.le, pG, pH])
    have key : ∀ {r u}, z r = some u → y r = some u ∧ H.need < num s' (some u) := fun {r u} e => by
      have := h r; rw [e] at this; exact follows_all hn share pH le this.1 this.2
    have ⟨hy, enough⟩ := key hq
    by_cases e : w.same = true
    · have all : ∀ r, y r = some v := fun r => (key (hq ▸ Guard.all_unique pH (h q).2 (ok.2 e r q ▸ (h r).2))).1
      obtain ⟨m, g, _⟩ := sample_good hd hn fit a y (fun _ => true) q rfl (by simp [hy])
      exact ⟨_, fun _ => some v, rich_round fG fH f mx (fun _ => some v) (fun _ _ _ => rfl) nofun
        (fun _ _ e => e ▸ ⟨all _, rfl, Nat.lt_of_le_of_lt le.1 enough, enough, .inr pH⟩), g, ⟨0, rfl⟩, support_all hn b v z⟩
    obtain ⟨y', fy, gy, cy⟩ := exists_filled_good hd hn a x x' y v
    let z' : Fin (d + 1) → Vote := fun j => if H.need < num s' (y' j) then y' j else none
    have hz : ∀ {j u}, z' j = some u ↔ H.need < num s' (some u) ∧ y' j = some u := Option.ite_none_right_eq_some.trans (and_congr_left fun e => by rw [e])
    refine ⟨y', z', rich_round fG fH f mx z' (fun e' => absurd e' e) (fun j e => by simp [pG, pH, fy j, e]) (fun j u e => ?_), gy,
      (share_pos hd hn cy ⟨q, hy⟩).imp fun j e => hz.2 ⟨enough, e⟩, support_share hn b ?_ fun ⟨r, hr⟩ j => ?_⟩
    · have ⟨k, e'⟩ := hz.1 e; exact ⟨e', e, Nat.lt_of_le_of_lt le.1 k, k, .inr pH⟩
    · exact share_mono cy (fun r hr => by simp [(key (beq_iff_eq.1 hr)).1]) fun j hj => by simp [hz.2 ⟨enough, beq_iff_eq.1 hj⟩]
    · rcases vote_cases (fy j) v with e | e
      · rw [hz.2 ⟨enough, e⟩]; nofun
      · rw [hz.2 ⟨(key hr).2, e⟩]; nofun
  · -- `all`, then `any`: whoever takes a value in `y` takes the same in `z`. So copy `y`, and take `v` in `z'` unless that machine took `!v`.
    have le := le.resolve_left (by simp [Guard.le, pG, pH])
    have key : ∀ {r u}, y r = some u → z r = some u ∧ G.need < num s' (some u) := fun {r u} e => by
      have := h r; rw [e] at this; exact follows_all hn share pG le this.2 this.1
    have other : ∀ {r}, z r = some v → y r ≠ some (!v) := fun e e' => by simp [(key e').1] at e
    obtain ⟨q', hq', o⟩ : ∃ q', y q' ≠ some (!v) ∧ (Mixed y → a ≠ none → y q' ≠ none) := by
      by_cases mx : Mixed y
      · obtain ⟨q', e⟩ := mx v; exact ⟨q', by simp [e], by simp [e]⟩
      · exact ⟨q, other hq, fun m => absurd m mx⟩
    obtain ⟨m, g, c, j, rfl⟩ := sample_good hd hn fit a y (fun r => y r != some (!v)) q' (bne_iff_ne.2 hq') o
    refine ⟨_, fun j => if y (m j) = some (!v) then some (!v) else some v,
      rich_round fG fH f mx (fun j => y (m j)) (fun e i j => ?_) (fun j e => by simp [pG, pH, e]) (fun j u (e : y (m j) = some u) => ?_),
      g, ⟨j, if_neg hq'⟩, support_share hn b ?_ fun _ j => by split <;> nofun⟩
    · exact Guard.all_unique pG (h (m j)).1 (ok.2 e (m i) (m j) ▸ (h (m i)).1)
    · have k := (key e).2; exact ⟨e, by rw [e]; cases u <;> cases v <;> rfl, k, Nat.lt_of_le_of_lt le.1 k, .inl pG⟩
    · exact share_mono c (fun r hr => bne_iff_ne.2 (other (beq_iff_eq.1 hr))) fun j hj => by simp [if_neg (bne_iff_ne.1 hj)]
  · exact (na.elim (· pG) (· pH)).elim

/-- If some large machine ends up with the decision `v`, some small machine can do so too, while the small inputs keep up. -/
theorem fork_wants (hd : 0 < d) (hn : 0 < n) {f : Bool} (fG : G.fits d f w) (fH : H.fits d f w) (le : G.le H ∨ H.le G) (fa : ∀ P, a = some P → P.fits d false) (fb : ∀ P, b = some P → P.fits d false)
    (hf : f = true → Exact s s') (st : Start s s') (fit : Fits (full x) (full x')) (r : round2 d n w G H s y z) (ra : tail d n a y i) (rb : tail d n b z c) {p : Fin n} {v : Bool} (hp : c p = some v) :
    ∃ i' c', (∃ y' z', round2 d (d + 1) w G H s' y' z' ∧ tail d (d + 1) a y' i' ∧ tail d (d + 1) b z' c') ∧ Fits (full (next x i)) (full (next x' i')) ∧ ∃ j, c' j = some v := by
  obtain ⟨S, ok, h⟩ := r
  obtain ⟨⟨q, hq⟩, done⟩ := wants hd hn fb rb hp
  have round : ∃ y' z', round2 d (d + 1) w G H s' y' z' ∧ Good a x x' y y' ∧ (∃ j, z' j = some v) ∧ slot d n (count fun q => supports b v (z q)) ≤ count (fun j => supports b v (z' j)) := by
    by_cases ex : Exact s s'
    · by_cases co : ∃ r, Corner d n w G H s (S r)
      · obtain ⟨r, co⟩ := co; exact wants_corner hd hn fG fH ex ok h fit a b co hq
      · exact wants_copies hd hn le (copy hd hn fG fH le ex ok (not_exists.1 co)) h fit a b hq
    · have rich := st.resolve_right ex
      obtain rfl : f = false := Bool.eq_false_iff.2 (mt hf ex)
      by_cases both : G.pred = .all ∧ H.pred = .all
      · exact wants_copies hd hn le (copy_all hd hn fG fH both.1 both.2 rich ok) h fit a b hq
      · exact wants_rich hd hn fG fH le (Decidable.not_and_iff_or_not.1 both) rich ok h fit a b hq
  obtain ⟨y', z', r', good, hv, enough⟩ := round
  obtain ⟨i', ri, keep⟩ := Good.done hd hn fa fit ra good
  obtain ⟨c', rc, hc⟩ := done z' hv enough
  exact ⟨i', c', ⟨y', z', r', ri, rc⟩, keep, hc⟩
end Machines
