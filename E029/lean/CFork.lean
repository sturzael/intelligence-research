import CKeep
/-! The turns at the fork once more, now for any way `K` in which the small inputs can keep up (`Keeper`). Where the input side goes on with a line, nothing is new: `K` does not matter yet, and the old lemmas are used as they are.
Only where the fork writes the inputs itself (`a = none`) the proofs are redone. The names are those of LWords, LTurn and LFork, in the namespace `Kept`. -/
namespace Machines.Kept
variable {n d : Nat} {K : (Fin n → Vote) → (Fin (d + 1) → Vote) → Prop} {l : Fin n} {l₀ : Fin (d + 1)}
  {a b : Option Line} {P : Line} {y z i c : Fin n → Vote} {u : Vote} {v w : Bool} {M : Fin (d + 1) → Prop} {Av : Vote → Vote → Prop}

/-- As `Machines.LGood`. -/
def LGood (K : (Fin n → Vote) → (Fin (d + 1) → Vote) → Prop) (l : Fin n) (l' : Fin (d + 1)) (a : Option Line) (y i : Fin n → Vote) (y' : Fin (d + 1) → Vote) : Prop := match a with
  | none => K y y'
  | some P => ((∀ j, y' j = none) ∧ ∀ p, i p = none) ∨ (P.first = .cast ∧ y' l' = y l) ∨
      (P.first ≠ .cast ∧ (Exact y y' ∨ (Rich y y' ∧ ((∃ p, i p ≠ none) ∨ P.stops = true))))
/-- As `Machines.Turn`. -/
def Turn (K : (Fin n → Vote) → (Fin (d + 1) → Vote) → Prop) (M : Fin (d + 1) → Prop) (Av : Vote → Vote → Prop) (l : Fin n) (a b : Option Line) (y z i : Fin n → Vote) (u : Vote) : Prop :=
  ∃ l', M l' ∧ ∃ y' z', (∀ j, Av (y' j) (z' j)) ∧ ((LGood K l l' a y i y' ∧ Ready l l' b z u z') ∨ Snare l' a b y' z')
/-- If the input side goes on with a line, this is a turn in the old sense, whatever the inputs were. -/
theorem Turn.of_old {stamped : Bool} {t : Nat} {x : Fin n → Bool} {τ : Fin n → Nat} {x' : Fin (d + 1) → Bool} {τ' : Fin (d + 1) → Nat}
    (h : Machines.Turn stamped t x τ x' τ' M Av l (some P) b y z i u) : Turn K M Av l (some P) b y z i u := h
/-- Some old inputs, for lemmas where they do not matter. -/
theorem some_rep (hd : 0 < d) (hn : 0 < n) : ∃ x', Rep d false (fun _ : Fin n => false) (fun _ => 0) x' fun _ => 0 := rep_start hd hn _

theorem turn_cross (m0 : M l₀) (av : Av (some (!v)) (some v)) : Turn K M Av l a b y z i u := by
  have big : ∀ w, d ≤ num (fun _ : Fin (d + 1) => some w) (some w) := fun w => by rw [num_const]; omega
  refine ⟨l₀, m0, fun _ => some (!v), fun _ => some v, fun _ => av, .inr (.inr ⟨!v, ?_, ?_⟩)⟩
  · cases a with
    | none => exact big _
    | some P => exact ⟨fun _ => rfl, .inl (big _)⟩
  · rw [Bool.not_not]; cases b with
    | none => exact ⟨0, rfl⟩
    | some Q => exact ⟨fun _ => rfl, .inl (big _)⟩
theorem turn_idle (hn : 0 < n) (kp : Keeper n d K) (m0 : M l₀) (av : Av none u) (o : ∀ p, i p = none) (hy : a = none → ∀ p, y p = none)
    (cl : ∀ Q, b = some Q → Q.first = .cast → ∀ v, u = some v → z l = some v) : Turn K M Av l a b y z i u := by
  refine ⟨l₀, m0, fun _ => none, fun _ => u, fun _ => av, .inl ⟨?_, ?_⟩⟩
  · cases a with
    | none => rw [LGood, funext (hy rfl)]; exact kp.blank
    | some P => exact .inl ⟨fun _ => rfl, o⟩
  · cases u with
    | none => exact .blank
    | some v => exact .all hn fun Q e c => cl Q e c v rfl
theorem turn_const (hd : 0 < d) (hn : 0 < n) (kp : Keeper n d K) (m0 : M l₀) (av : Av (some w) (some w)) (hy : ∀ p, y p = some w) (hz : ∀ p, z p = some w)
    (hu : b = none → u = some w) : Turn K M Av l a b y z i u := by
  cases a with
  | some P => obtain ⟨x', rep⟩ := some_rep (n := n) hd hn; exact .of_old (Machines.turn_const (t := 0) hd hn rep (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0) m0 av hy hz hu)
  | none =>
  have ex : ∀ {z : Fin n → Vote}, (∀ p, z p = some w) → Exact z fun _ : Fin (d + 1) => some w := fun {z} hz => by
    refine ⟨.inl fun q => by simp [hz], fits_of hn fun q => ?_⟩
    rw [hz q, num_const]; exact Nat.le_succ_of_le (slot_le hn (num_le _ _))
  refine ⟨l₀, m0, fun _ => some w, fun _ => some w, fun _ => av, .inl ⟨?_, ?_⟩⟩
  · obtain ⟨m, k⟩ := kp.any hn y; simpa [hy] using k
  · cases b with
    | none => rw [hu rfl]; exact ⟨0, rfl, nofun⟩
    | some Q =>
      by_cases c : Q.first = .cast
      · exact .inr (.inl ⟨c, (hz l).symm⟩)
      · exact .inr (.inr ⟨c, .inl (ex hz)⟩)

/-! ### The fork writes the inputs itself -/

theorem Turn.any_leader (r7 : ∀ Q, b = some Q → Q.first ≠ .cast) (m0 : M l₀) (h : Turn K (fun _ => True) Av l none b y z i u) : Turn K M Av l none b y z i u := by
  obtain ⟨l', -, y', z', av, h⟩ := h
  refine ⟨l₀, m0, y', z', av, h.imp (fun ⟨g, r⟩ => ⟨g, ?_⟩) (.imp_right fun ⟨w, g, r⟩ => ⟨w, g, ?_⟩)⟩
  · cases b with
    | none => exact r
    | some Q => exact r.imp_right (.imp_left fun h => absurd h.1 (r7 Q rfl))
  · cases b with
    | none => exact r
    | some Q => exact ⟨fun h => absurd h (r7 Q rfl), r.2⟩
theorem snare_out (hd : 0 < d) (av : Av (some w) (some w)) {e : Vote} (av' : Av e (some (!w))) (op : ∀ Q, b = some Q → Q.stops = false) : Turn K (fun _ => True) Av l none b y z i u := by
  obtain ⟨y', z', h, ⟨-, hz⟩, ⟨j, -⟩, big, -, -, few⟩ := one_other hd av av' 0
  have lead : ∃ l' : Fin (d + 1), ∀ Q, b = some Q → Q.first = .cast → z' l' = some (!w) := by
    by_cases c : ∃ Q, b = some Q ∧ Q.first = .cast
    · exact ⟨0, fun _ _ _ => hz⟩
    · exact ⟨j, fun Q hQ e => absurd ⟨Q, hQ, e⟩ c⟩
  obtain ⟨l', hb⟩ := lead
  refine ⟨l', trivial, y', z', h, .inr (.inr ⟨w, ?_, ?_⟩)⟩
  · exact big
  · cases b with
    | none => exact ⟨0, hz⟩
    | some Q => exact ⟨hb Q rfl, .inr ⟨op Q rfl, ⟨0, hz⟩, few nofun⟩⟩
theorem direct_diag (hd : 0 < d) (kp : Keeper n d K) (av : ∀ v, Av (some v) (some v)) : Turn K (fun _ => True) Av l none b y z i none := by
  by_cases op : ∀ Q, b = some Q → Q.stops = false
  · exact snare_out (w := true) hd (av _) (av _) op
  · obtain ⟨Q, rfl, sQ⟩ : ∃ Q, b = some Q ∧ Q.stops = true := by simpa using op
    obtain ⟨y', k, fill, mix, -⟩ := kp.filled y
    exact ⟨0, trivial, y', y', fun j => by obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (fill j); rw [hv]; exact av v, .inl ⟨k, .inr (.inr ⟨stops_first sQ, .inr (.inl ⟨rfl, sQ, mix⟩)⟩)⟩⟩
theorem direct_two (hd : 0 < d) (kp : Keeper n d K) (av : Av (some w) (some w)) (av' : Av none (some (!w)))
    (one : ∀ q, y q ≠ some (!w)) {p q : Fin n} (hp : y p = some w) (hq : y q = none) : Turn K (fun _ => True) Av l none b y z i none := by
  by_cases op : ∀ Q, b = some Q → Q.stops = false
  · exact snare_out hd av av' op
  · obtain ⟨Q, rfl, sQ⟩ : ∃ Q, b = some Q ∧ Q.stops = true := by simpa using op
    obtain ⟨m, k, ⟨j, hj⟩, j', hj'⟩ := kp.two y w one p q hp hq
    refine ⟨0, trivial, _, fun j => if y (m j) = some w then some w else some (!w), fun j => ?_, .inl ⟨k, .inr (.inr ⟨stops_first sQ, .inr (.inl ⟨rfl, sQ, (Bool.forall_bool' w).2 ⟨⟨j, if_pos hj⟩, j', if_neg (by rw [hj']; nofun)⟩⟩)⟩)⟩⟩
    rcases value_or_blank (one (m j)) with e | e <;> simp [e, av, av']
/-- **Where copying works and the fork writes the inputs itself.** If both values are written, a part of the large machines can no longer be copied freely, because the numbers of writers may have to be exact (lucky toss). Then the nesting of the two fields helps. -/
theorem direct_copies (hd : 0 < d) (hn : 0 < n) (kp : Keeper n d K) (m0 : M l₀) (av : ∀ q, Av (y q) (z q)) (lo : Loose Av)
    (r7 : ∀ Q, b = some Q → Q.first ≠ .cast) (F : Facts l none b y z i u) : Turn K M Av l none b y z i u := by
  by_cases cr : ∃ v, Av (some (!v)) (some v)
  · obtain ⟨v, h⟩ := cr; exact turn_cross m0 h
  have part := lo.part (not_exists.1 cr)
  cases u with
  | some v =>
    obtain ⟨q, hq⟩ := F.value v rfl
    rcases mixed_or_single y with my | sy
    · -- Whatever `z'` is, this is enough.
      have enough : ∀ y' z', K y y' → (∀ j, Av (y' j) (z' j)) → slot d n (num z (some v)) ≤ num z' (some v) → ((∃ q, z q = some (!v)) → Filled z') → Turn K M Av l none b y z i (some v) := fun y' z' k a h f =>
        ⟨l₀, m0, y', z', a, .inl ⟨k, .of_share hd hn ⟨q, hq⟩ h f fun Q e c => absurd c (r7 Q e)⟩⟩
      rcases part with pt | pt
      · -- `z` is a part of `y`. Write both values, without blanks.
        have yz : ∀ {q v}, z q = some v → y q = some v := fun {q v} h => pt _ _ (h ▸ av q)
        obtain ⟨y', k, fill, mix, share⟩ := kp.filled y
        have : ∀ j, ∃ u, Av (y' j) u ∧ ((∃ q, z q = y' j) → u = y' j) := fun j => by
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (fill j)
          by_cases e : ∃ q, z q = y' j
          · obtain ⟨q, hq⟩ := e; exact ⟨y' j, by have := av q; rw [yz (hq.trans hw), hq] at this; rwa [hw] at this ⊢, fun _ => rfl⟩
          · obtain ⟨r, hr⟩ := my w
            refine ⟨z r, by rw [hw, ← hr]; exact av r, fun h => absurd h e⟩
        obtain ⟨z', hz'⟩ := Classical.skolem.1 this
        refine enough y' z' k (fun j => (hz' j).1) ?_ fun ⟨r, hr⟩ j => ?_
        · exact share_mono (share v) (fun r hr => by simpa using yz (by simpa using hr)) fun j hj => by
            have : y' j = some v := by simpa using hj
            simpa [this] using (hz' j).2 ⟨q, hq.trans this.symm⟩
        · rw [(hz' j).2 ((vote_cases (fill j) v).elim (fun e => ⟨q, hq.trans e.symm⟩) fun e => ⟨r, hr.trans e.symm⟩)]; exact fill j
      · -- `y` is a part of `z`.
        have yz : ∀ {q v}, y q = some v → z q = some v := fun {q v} h => pt _ _ (h ▸ av q)
        have vv : ∀ v, Av (some v) (some v) := fun v => by obtain ⟨q, hq⟩ := my v; have := av q; rwa [hq, yz hq] at this
        by_cases e : ∃ r, z r = some v ∧ y r = none
        · -- Who writes nothing can decide `v`.
          obtain ⟨r, h1, h2⟩ := e
          obtain ⟨m, k, share, -⟩ := kp.mixed y my (!v)
          refine enough _ (fun j => if y (m j) = some (!v) then some (!v) else some v) k (fun j => ?_) ?_ fun _ j => ?_
          · rcases e : y (m j) with _ | v'
            · simpa [e, h1, h2] using av r
            · by_cases h : v' = !v
              · subst h; simpa [e] using vv _
              · obtain rfl : v' = v := by cases v <;> cases v' <;> simp_all
                simpa [e] using vv _
          · exact share_mono share (fun r hr => bne_iff_ne.2 fun e => by rw [beq_iff_eq, yz e] at hr; cases v <;> cases hr) fun j hj => by simp at hj; simp [hj]
          · by_cases e : y (m j) = some (!v) <;> simp [e]
        · obtain ⟨y', k, fill, mix, share⟩ := kp.filled y
          refine enough y' y' k (fun j => by obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (fill j); rw [hw]; exact vv w) ?_ fun _ => fill
          refine share_mono (share v) (fun r hr => ?_) fun _ => id
          have hr : z r = some v := by simpa using hr
          rcases h : y r with _ | w
          · exact absurd ⟨r, hr, h⟩ e
          · rw [yz h] at hr; simpa using hr
    · obtain ⟨m, k, share, ⟨j, hj⟩, -⟩ := kp.single y sy (fun q => helps b v (z q)) q (by rcases helps_cases b v with e | e <;> simp [e, hq])
      refine ⟨l₀, m0, _, _, fun j => av (m j), .inl ⟨k, ?_⟩⟩
      cases b with
      | none => exact ⟨j, (congrArg z hj).trans hq, nofun⟩
      | some Q => exact .inr (.inr ⟨r7 Q rfl, .inr (.inr (.inr ⟨v, rfl, ⟨j, (congrArg z hj).trans hq⟩, share⟩))⟩)
  | none =>
  rcases mixed_or_single z with mz | sz
  · by_cases di : ∀ v, Av (some v) (some v)
    · exact (direct_diag hd kp di).any_leader r7 m0
    rcases part with pt | pt
    · exact absurd (fun v => by obtain ⟨q, hq⟩ := mz v; have := av q; rw [hq] at this; rwa [pt _ _ this] at this) di
    have vv : ∀ {q v}, y q = some v → Av (some v) (some v) := fun {q v} h => by have := av q; rw [h] at this; rwa [pt _ _ this] at this
    have yz : ∀ {q v}, y q = some v → z q = some v := fun {q v} h => pt _ _ (h ▸ av q)
    by_cases sil : ∀ q, y q = none
    · have nz : ∀ q, Av none (z q) := fun q => by have := av q; rwa [sil q] at this
      by_cases e : ∃ q, z q = none
      · obtain ⟨q, hq⟩ := e; exact turn_idle hn kp m0 (hq ▸ nz q) (F.none_in sil) (fun _ => sil) nofun
      · cases b with
        | none => exact absurd (F.direct rfl) e
        | some Q =>
          obtain ⟨z', rich, -⟩ := rich_at hd hn z 0 true
          refine ⟨l₀, m0, fun _ => none, z', fun j => ?_, .inl ⟨?_, .inr (.inr ⟨r7 Q rfl, .inl (rich.exact hn fun q h => e ⟨q, h⟩)⟩)⟩⟩
          · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (rich.1 j); obtain ⟨q, hq⟩ := mz v; rw [hv, ← hq]; exact nz q
          · rw [LGood, funext sil]; exact kp.blank
    · obtain ⟨p, hp⟩ := Classical.not_forall.1 sil
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hp
      have one : ∀ q, y q ≠ some (!w) := fun q h => di ((Bool.forall_bool' w).2 ⟨vv hw, vv h⟩)
      obtain ⟨q, hq⟩ := mz (!w)
      have yq : y q = none := (value_or_blank (one q)).resolve_left fun e => by rw [yz e] at hq; cases w <;> cases hq
      exact (direct_two hd kp (vv hw) (by have := av q; rwa [yq, hq] at this) one hw yq).any_leader r7 m0
  · -- `z` has at most one value. Copy, and let the blanks of `z` have their share.
    have nest : (∀ q, y q = none → z q = none) ∨ ∀ q, z q = none → y q = none :=
      part.imp (fun pt => blank_part fun {q v} h => pt _ _ (h ▸ av q)) fun pt => blank_part fun {q v} h => pt _ _ (h ▸ av q)
    by_cases e : ∃ q, z q = none
    · obtain ⟨q, hq⟩ := e
      have enough : ∀ m : Fin (d + 1) → Fin n, K y (fun j => y (m j)) → slot d n (count fun q => z q == none) ≤ count (fun j => z (m j) == none) → z (m 0) = none → Turn K M Av l none b y z i none := fun m k share z0 => by
        refine ⟨l₀, m0, _, _, fun j => av (m j), .inl ⟨k, ?_⟩⟩
        cases b with
        | none => exact ⟨0, z0, fun _ => rfl⟩
        | some Q => exact .inr (.inr ⟨r7 Q rfl, .inr (.inr (.inl ⟨rfl, sz, share⟩))⟩)
      rcases mixed_or_single y with my | sy
      · -- `!w` is the only value that `z` may have, and who has it there has it in `y` too.
        obtain ⟨w, hw⟩ := sz
        have yz : ∀ {q v}, z q = some v → y q = some v := fun {q v} h => by
          rcases part with pt | pt
          · exact pt _ _ (h ▸ av q)
          · obtain ⟨r, hr⟩ := my w; exact absurd (pt _ _ (hr ▸ av r)) (hw r)
        by_cases e : ∃ r, y r = some (!w) ∧ z r = none
        · obtain ⟨y', k, fill, -⟩ := kp.filled y
          have blank : ∀ v, Av (some v) none := (Bool.forall_bool' w).2 ⟨?_, ?_⟩
          · exact ⟨l₀, m0, y', fun _ => none, fun j => by obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (fill j); rw [hv]; exact blank v, .inl ⟨k, .blank⟩⟩
          · obtain ⟨r, hr⟩ := my w
            have : z r = none := Option.eq_none_iff_forall_ne_some.2 fun v h => hw r (by rw [h, ← yz h, hr])
            rw [← hr, ← this]; exact av r
          · obtain ⟨r, h1, h2⟩ := e; rw [← h1, ← h2]; exact av r
        · obtain ⟨m, k, share, z0⟩ := kp.mixed y my (!w)
          have same : ∀ r, z r = none ↔ y r ≠ some (!w) := fun r => by
            refine ⟨fun h h' => e ⟨r, h', h⟩, fun h => Option.eq_none_iff_forall_ne_some.2 fun v h' => ?_⟩
            have := yz h'; refine (vote_cases (u := z r) (by rw [h']; nofun) w).elim (hw r) fun h'' => h (yz h'')
          have same' : ∀ r, (z r == none) = (y r != some (!w)) := fun r => by rw [Bool.eq_iff_iff, beq_iff_eq, bne_iff_ne]; exact same r
          exact enough m k (by simp only [same']; exact share) ((same _).2 z0)
      obtain ⟨m, k, share, -, zero⟩ := kp.single y sy (fun q => z q == none) q (by simp [hq])
      refine enough m k share (beq_iff_eq.1 (zero ?_))
      rcases nest with h | h
      · exact (Classical.exists_or_forall_not fun r => y r = none).imp_left fun ⟨r, hr⟩ => ⟨r, by simp [h r hr], hr⟩
      · exact .inl ⟨q, by simp [hq], h q hq⟩
    · cases b with
      | none => exact absurd (F.direct rfl) e
      | some Q =>
        obtain ⟨m, k⟩ := kp.any hn y
        exact ⟨l₀, m0, _, _, fun j => av (m j), .inl ⟨k, .inr (.inr ⟨r7 Q rfl, .inr (.inr (.inl ⟨rfl, sz, by rw [num_zero.2 fun q h => e ⟨q, h⟩, slot_zero hn]; exact Nat.zero_le _⟩))⟩)⟩⟩


/-- As `Machines.turn_copies`. -/
theorem turn_copies (hd : 0 < d) (hn : 0 < n) (av : ∀ q, Av (y q) (z q)) (lo : Loose Av) (r7 : b = none → P.first ≠ .cast)
    (F : Facts l (some P) b y z i u) : Turn K (fun _ => True) Av l (some P) b y z i u := by
  obtain ⟨x', rep⟩ := some_rep (n := n) hd hn; exact .of_old (Machines.turn_copies (t := 0) hd hn rep av lo r7 F)

/-- As `Machines.turn_any_all`. -/
theorem turn_any_all (hd : 0 < d) (hn : 0 < n) (kp : Keeper n d K) (av : ∀ v, Av (some v) none) (av' : ∀ q v, z q = some v → Av (some v) (some v)) (yz : ∀ q v, z q = some v → y q = some v)
    (r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast) (F : Facts l a b y z i (some v)) : Turn K (fun _ => True) Av l a b y z i (some v) := by
  obtain ⟨q, hq⟩ := F.value v rfl
  cases a with
  | some P => exact .of_old (Machines.turn_any_all (stamped := false) (t := 0) (x := fun _ => false) (τ := fun _ => 0) (x' := fun _ => false) (τ' := fun _ => 0) hd hn (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0) av av' yz r7 F)
  | none =>
    obtain ⟨y', k, fill, mix, share⟩ := kp.filled y
    -- `z'` has the value of `y'` if that occurs in `z`, and is blank elsewhere.
    have : ∀ j, ∃ u, Av (y' j) u ∧ ((∃ q, z q = y' j) → u = y' j) := fun j => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (fill j)
      by_cases e : ∃ q, z q = y' j
      · obtain ⟨q, hq⟩ := e; exact ⟨y' j, by rw [hv]; exact av' q v (hq.trans hv), fun _ => rfl⟩
      · exact ⟨none, by rw [hv]; exact av v, fun h => absurd h e⟩
    obtain ⟨z', hz'⟩ := Classical.skolem.1 this
    refine ⟨0, trivial, y', z', fun j => (hz' j).1, .inl ⟨k, .of_share hd hn ⟨q, hq⟩ ?_ (fun ⟨r, hr⟩ j => ?_) fun Q h e => absurd e (r7 (.inl rfl) Q (.inr h))⟩⟩
    · exact share_mono (share v) (fun r hr => by simpa using yz r v (by simpa using hr)) fun j hj => by
        have : y' j = some v := by simpa using hj
        simpa [this] using (hz' j).2 ⟨q, hq.trans this.symm⟩
    · rw [(hz' j).2 ((vote_cases (fill j) v).elim (fun e => ⟨q, hq.trans e.symm⟩) fun e => ⟨r, hr.trans e.symm⟩)]; exact fill j

/-- As `Machines.turn_all_any`. -/
theorem turn_all_any (hd : 0 < d) (hn : 0 < n) (kp : Keeper n d K) (av : ∀ v, Av none (some v)) (av' : ∀ q v, y q = some v → Av (some v) (some v)) (yz : ∀ q v, y q = some v → z q = some v)
    (r7 : a = none ∨ b = none → ∀ P, a = some P ∨ b = some P → P.first ≠ .cast) (wr : ∃ q, y q ≠ none) (w : u = none → ∃ p, i p ≠ none) (F : Facts l a b y z i u) :
    Turn K (fun _ => True) Av l a b y z i u := by
  cases a with
  | some P => obtain ⟨x', rep⟩ := some_rep (n := n) hd hn; exact .of_old (Machines.turn_all_any (t := 0) hd hn rep (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0) av av' yz r7 wr w F)
  | none =>
  -- Everybody has `w` in `y`, and then also in `z`.
  have const : ∀ w, (∀ q, y q = some w) → Turn K (fun _ => True) Av l none b y z i u := fun w h =>
    turn_const (l₀ := 0) hd hn kp trivial (av' ⟨0, hn⟩ w (h _)) h (fun q => yz q w (h q)) fun e => by obtain ⟨q, hq⟩ := F.direct e; rw [← hq]; exact yz q w (h q)
  obtain ⟨p, hp⟩ := wr
  obtain ⟨w', hp⟩ := Option.ne_none_iff_exists'.1 hp
  have r7 : ∀ Q, b = some Q → Q.first ≠ .cast := fun Q h => r7 (.inl rfl) Q (.inr h)
  cases u with
  | none =>
    rcases mixed_or_single y with my | ⟨v, one⟩
    · exact direct_diag hd kp fun v => by obtain ⟨q, hq⟩ := my v; exact av' q v hq
    · obtain rfl : v = !w' := Bool.eq_not.2 fun e => one p (e ▸ hp)
      by_cases e : ∃ q, y q = none
      · obtain ⟨q, hq⟩ := e; exact direct_two hd kp (av' p w' hp) (av _) one hp hq
      · exact const w' fun q => (value_or_blank (one q)).resolve_right fun h => e ⟨q, h⟩
  | some v =>
    -- Copy `y`, and take `v` in `z'` unless that machine took `!v`.
    obtain ⟨q, hq⟩ := F.value v rfl
    have other : ∀ {r}, z r = some v → y r ≠ some (!v) := fun {r} h h' => by rw [yz r _ h'] at h; cases v <;> cases h
    obtain ⟨m, k, share⟩ : ∃ m : Fin (d + 1) → Fin n, K y (fun j => y (m j)) ∧ slot d n (count fun r => y r != some (!v)) ≤ count fun j => y (m j) != some (!v) := by
      rcases mixed_or_single y with my | sy
      · obtain ⟨m, k, share, -⟩ := kp.mixed y my (!v); exact ⟨m, k, share⟩
      · obtain ⟨m, k, share, -⟩ := kp.single y sy (fun r => y r != some (!v)) q (bne_iff_ne.2 (other hq)); exact ⟨m, k, share⟩
    refine ⟨0, trivial, _, fun j => if y (m j) = some (!v) then some (!v) else some v, fun j => ?_, .inl ⟨k, .of_share hd hn ⟨q, hq⟩ ?_ (fun _ j => ?_) fun Q h e => absurd e (r7 Q h)⟩⟩
    · rcases e : y (m j) with _ | v'
      · simpa [e] using av v
      · by_cases h : v' = !v
        · subst h; simpa [e] using av' _ _ e
        · obtain rfl : v' = v := by cases v <;> cases v' <;> simp_all
          simpa [e] using av' _ _ e
    · exact share_mono share (fun r hr => bne_iff_ne.2 (other (beq_iff_eq.1 hr))) fun j hj => by simp at hj; simp [hj]
    · by_cases e : y (m j) = some (!v) <;> simp [e]
end Machines.Kept
