import Base
import Leaders
/-!
A search through everything that a small system can do, for algorithms with leaders and timestamps. It is simple enough for Lean's kernel to carry it out (see Paxos.lean).
Timestamps grow for ever. But all that the machines ever see of them is which value is the latest in which group of machines. So a finite table can stand for the inputs and their times.
Lean 4.24.0, no Mathlib.
-/
namespace Machines.Search
variable {d n : Nat} {l : Fin n} {α : Type}

/-! ### Everything a phase can do -/

/-- All ways to choose one entry from the list of every machine. -/
def choices : {n : Nat} → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [fun p => p.elim0]
  | _ + 1, L => (L 0).flatMap fun b => (choices fun p => L p.succ).map fun f => Fin.cases b f
/-- No choice is missing. -/
theorem mem_choices : ∀ {n : Nat} {L : Fin n → List α} {f : Fin n → α}, (∀ p, f p ∈ L p) → f ∈ choices L
  | 0, _, _, _ => by simp only [choices, List.mem_singleton]; funext p; exact p.elim0
  | _ + 1, _, f, h => by
    simp only [choices, List.mem_flatMap, List.mem_map]
    exact ⟨f 0, h 0, _, mem_choices fun p => h p.succ, funext fun p => by cases p using Fin.cases <;> rfl⟩

/-- All groups of machines. -/
def groups (n : Nat) : List (Fin n → Bool) := choices fun _ => [false, true]
/-- All that a machine can hold in one field. -/
def votes : List Vote := [none, some false, some true]
/-- No group is missing. -/
theorem mem_groups (S : Fin n → Bool) : S ∈ groups n := mem_choices fun p => by cases S p <;> simp
/-- No vote is missing. -/
theorem mem_votes (u : Vote) : u ∈ votes := by rcases u with _ | _ | _ <;> simp [votes]
/-- No machine is missing. -/
theorem mem_machines (p : Fin n) : p ∈ List.finRange n := List.mem_ofFn.2 ⟨p, rfl⟩

instance (G : Guard) (h : Bool → Nat) (v : Bool) : Decidable (G.allows d n h v) := by
  rcases G with ⟨k, _ | _ | _ | _⟩ <;> cases v <;> exact inferInstanceAs (Decidable (_ ∧ _))
instance (G : Guard) (h : Bool → Nat) : (u : Vote) → Decidable (G.gives d n h u)
  | some v => inferInstanceAs (Decidable (G.allows d n h v))
  | none => inferInstanceAs (Decidable (∀ v, ¬ G.allows d n h v))

/-- Can machine `p` end a round with `u` in one field and `w` in the other? All groups that it may hear are tried. If the network promises that all hear the same machines, this is ignored. -/
def can (d n : Nat) (l : Fin n) (k : Link) (G H : Guard) (x : Sent n) (p : Fin n) (u w : Vote) : Bool :=
  if k.way = .conv ∧ p ≠ l then u == none && w == none else
  (groups n).any fun S => k.net.hear.all (fun c => decide (c * n < d * count S)) && (!k.lead || S l) &&
    decide (G.gives d n (x (k.counts l S)) u) && decide (H.gives d n (x (k.counts l S)) w)
/-- What a machine writes in a round, it can write. -/
theorem can_of_round2 {k : Link} {G H : Guard} {x : Sent n} {y z : Fin n → Vote} (h : k.round2 d n l G H x y z) (p : Fin n) : can d n l k G H x p (y p) (z p) = true := by
  obtain ⟨S, ⟨hear, -, lead⟩, h⟩ := h
  have h := h p
  unfold can
  split at h
  · next c => simp [c, h]
  · next c =>
    rw [if_neg c, List.any_eq_true]
    refine ⟨S p, mem_groups _, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, h, and_true]
    constructor
    · cases e : k.net.hear with
      | none => rfl
      | some c' => simpa using hear c' e p fun w => Classical.byContradiction fun hp => c ⟨w, hp⟩
    · cases e : k.lead <;> simp [lead, e]
/-- What each machine can write on its own, all can write together. -/
theorem round2_of_can {k : Link} {G H : Guard} {x : Sent n} {y z : Fin n → Vote} (same : k.net.same = false) (h : ∀ p, can d n l k G H x p (y p) (z p) = true) :
    k.round2 d n l G H x y z := by
  have h (p) : ∃ S, ((∀ c, k.net.hear = some c → (k.way = .conv → p = l) → c * n < d * count S) ∧ (k.lead = true → S l = true)) ∧
      if k.way = .conv ∧ p ≠ l then y p = none ∧ z p = none else G.gives d n (x (k.counts l S)) (y p) ∧ H.gives d n (x (k.counts l S)) (z p) := by
    have h := h p
    unfold can at h
    split at h
    · next c => exact ⟨fun _ => true, ⟨fun _ _ w => absurd (w c.1) c.2, fun _ => rfl⟩, by simpa [c] using h⟩
    · next c =>
      obtain ⟨S, -, h⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨S, ⟨fun c' e _ => by simpa [e] using h.1.1.1, fun e => by simpa [e] using h.1.1.2⟩, by simp only [if_neg c]; exact ⟨h.1.2, h.2⟩⟩
  obtain ⟨S, h⟩ := Classical.axiomOfChoice h
  exact ⟨S, ⟨fun c e p => (h p).1.1 c e, by simp [same], fun e p => (h p).1.2 e⟩, fun p => (h p).2⟩
/-- A round that fills one field is one that fills two with the same. -/
theorem round_twice {k : Link} {G : Guard} {x : Sent n} {y : Fin n → Vote} : k.round d n l G x y ↔ k.round2 d n l G G x y y := by
  simp only [Link.round, Link.round2, and_self]

/-- All fields that a round can fill. -/
def fills (d n : Nat) (l : Fin n) (k : Link) (G : Guard) (x : Sent n) : List (Fin n → Vote) := choices fun p => votes.filter fun u => can d n l k G G x p u u
/-- All pairs of fields that a round can fill. -/
def fills2 (d n : Nat) (l : Fin n) (k : Link) (G H : Guard) (x : Sent n) : List (Fin n → Vote × Vote) :=
  choices fun p => (votes.flatMap fun u => votes.map fun w => (u, w)).filter fun u => can d n l k G H x p u.1 u.2
/-- All fields that a line can end with. -/
def ends (d n : Nat) (l : Fin n) : Line → Sent n → List (Fin n → Vote)
  | .last k G, x => fills d n l k G x
  | .more k G rest, x => (fills d n l k G x).flatMap fun z => ends d n l rest (heard z)
/-- The same if the line may be missing. Then the field is `y`. -/
def endsOr (d n : Nat) (l : Fin n) (y : Fin n → Vote) (x : Sent n) : Option Line → List (Fin n → Vote)
  | none => [y]
  | some P => ends d n l P x
/-- Everything a phase can do: new inputs, and with each of them all the decisions that are possible. -/
def outs (d n : Nat) (l : Fin n) : Stage → Sent n → List ((Fin n → Vote) × List (Fin n → Vote))
  | .stem k G rest, x => (fills d n l k G x).flatMap fun y => outs d n l rest (heard y)
  | .fork k G H a b, x => (fills2 d n l k G H x).flatMap fun yz =>
      (endsOr d n l (fun p => (yz p).1) (heard fun p => (yz p).1) a).map fun i => (i, endsOr d n l (fun p => (yz p).2) (heard fun p => (yz p).2) b)
  | .apart a b, x => (endsOr d n l (fun _ => none) x a).map fun i => (i, endsOr d n l (fun _ => none) x b)

/-- No field is missing in `fills`. -/
theorem mem_fills {k : Link} {G : Guard} {x : Sent n} {y : Fin n → Vote} (h : k.round d n l G x y) : y ∈ fills d n l k G x :=
  mem_choices fun p => List.mem_filter.2 ⟨mem_votes _, can_of_round2 (round_twice.1 h) p⟩
/-- No pair is missing in `fills2`. -/
theorem mem_fills2 {k : Link} {G H : Guard} {x : Sent n} {y z : Fin n → Vote} (h : k.round2 d n l G H x y z) : (fun p => (y p, z p)) ∈ fills2 d n l k G H x :=
  mem_choices fun p => List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, mem_votes _, List.mem_map.2 ⟨_, mem_votes _, rfl⟩⟩, can_of_round2 h p⟩
/-- No field is missing in `ends`. -/
theorem mem_ends : ∀ {P : Line} {x : Sent n} {y : Fin n → Vote}, P.run d n l x y → y ∈ ends d n l P x
  | .last .., _, _, h => mem_fills h
  | .more .., _, _, ⟨z, h, h'⟩ => List.mem_flatMap.2 ⟨z, mem_fills h, mem_ends h'⟩
/-- No field is missing in `endsOr`. -/
theorem mem_endsOr {y i : Fin n → Vote} {x : Sent n} : ∀ {a : Option Line}, (match a with | none => i = y | some P => P.run d n l x i) → i ∈ endsOr d n l y x a
  | none, h => by simp [endsOr, h]
  | some _, h => mem_ends h
/-- Nothing that a phase can do is missing in `outs`. -/
theorem mem_outs : ∀ {A : Stage} {x : Sent n} {i c : Fin n → Vote}, A.run d n l x i c → ∃ cs, (i, cs) ∈ outs d n l A x ∧ c ∈ cs
  | .stem .., _, _, _, ⟨y, h, h'⟩ => have ⟨cs, m, hc⟩ := mem_outs h'; ⟨cs, List.mem_flatMap.2 ⟨y, mem_fills h, m⟩, hc⟩
  | .fork .., _, _, _, ⟨_, _, h, ha, hb⟩ => ⟨_, List.mem_flatMap.2 ⟨_, mem_fills2 h, List.mem_map.2 ⟨_, mem_endsOr ha, rfl⟩⟩, mem_endsOr hb⟩
  | .apart .., _, _, _, ⟨ha, hb⟩ => ⟨_, List.mem_map.2 ⟨_, mem_endsOr ha, rfl⟩, mem_endsOr hb⟩

/-! ### Tables instead of timestamps -/

/-- The latest value in the group `S`, looked up in the table `s`. A table is a number below `2 ^ 2 ^ n`. It has one binary digit for every group. -/
def read : {n : Nat} → Nat → (Fin n → Bool) → Bool
  | 0, s, _ => s == 1
  | n + 1, s, S => if S 0 then read (s / 2 ^ 2 ^ n) fun p => S p.succ else read (s % 2 ^ 2 ^ n) fun p => S p.succ
/-- What the machines send when they send their inputs, according to the table `s`. -/
def seen (s : Nat) : Sent n := fun S v => if read s S = v then count S else 0
/-- The table after the machines have written the new inputs `i`. -/
def update : {n : Nat} → Nat → (Fin n → Vote) → Nat
  | 0, s, _ => s
  | n + 1, s, i => update (s % 2 ^ 2 ^ n) (fun p => i p.succ) + 2 ^ 2 ^ n * match i 0 with
    | none => update (s / 2 ^ 2 ^ n) fun p => i p.succ
    | some false => 0
    | some true => update (2 ^ 2 ^ n - 1) fun p => i p.succ

/-- With one machine more, a table has twice as many digits. -/
theorem pow_step (n : Nat) : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by rw [Nat.pow_succ 2 n, Nat.mul_two, Nat.pow_add]
/-- Updated tables are not too big. -/
theorem update_lt : ∀ {n s : Nat} {i : Fin n → Vote}, s < 2 ^ 2 ^ n → update s i < 2 ^ 2 ^ n
  | 0, _, _, h => h
  | n + 1, s, i, h => by
    have pos : 0 < 2 ^ 2 ^ n := Nat.two_pow_pos _
    have join {a b B : Nat} (ha : a < B) (hb : b < B) : a + B * b < B * B := by have := Nat.mul_le_mul_left B hb; rw [Nat.mul_succ] at this; omega
    rw [pow_step] at h ⊢
    refine join (update_lt (Nat.mod_lt _ pos)) ?_
    split
    · exact update_lt (Nat.div_lt_of_lt_mul h)
    · exact pos
    · exact update_lt (by omega)
/-- In the table 0 every value is `false`. -/
theorem read_zero : ∀ {n : Nat} {S : Fin n → Bool}, read 0 S = false
  | 0, _ => rfl
  | n + 1, S => by simp [read, read_zero]
/-- In the largest table every value is `true`. -/
theorem read_full : ∀ {n : Nat} {S : Fin n → Bool}, read (2 ^ 2 ^ n - 1) S = true
  | 0, _ => rfl
  | n + 1, S => by
    have pos : 0 < 2 ^ 2 ^ n := Nat.two_pow_pos _
    have e : 2 ^ 2 ^ (n + 1) - 1 = (2 ^ 2 ^ n - 1) + 2 ^ 2 ^ n * (2 ^ 2 ^ n - 1) := by
      have := Nat.le_mul_of_pos_left (2 ^ 2 ^ n) pos
      rw [pow_step, Nat.mul_sub, Nat.mul_one]; omega
    rw [read, e, Nat.add_mul_div_left _ _ pos, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.zero_add, read_full, ite_self]
/-- If somebody in the group wrote, the new value counts, and if both values were written, the smaller one. Otherwise the old value stays. -/
theorem read_update : ∀ {n s : Nat} {i : Fin n → Vote} {S : Fin n → Bool}, s < 2 ^ 2 ^ n →
    (read (update s i) S = true ↔ (∀ q, S q = true → i q ≠ some false) ∧ ((∃ q, S q = true ∧ i q = some true) ∨ read s S = true))
  | 0, _, _, _, _ => ⟨fun h => ⟨fun q => q.elim0, .inr h⟩, fun h => h.2.elim (fun ⟨q, _⟩ => q.elim0) id⟩
  | n + 1, s, i, S, h => by
    have pos : 0 < 2 ^ 2 ^ n := Nat.two_pow_pos _
    rw [pow_step] at h
    have lt := update_lt (i := fun p => i p.succ) (Nat.mod_lt s pos)
    rw [read, read, update, Nat.add_mul_div_left _ _ pos, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, Nat.zero_add, Fin.forall_fin_succ, Fin.exists_fin_succ]
    cases hS : S 0 with
    | false => simpa using read_update (Nat.mod_lt s pos)
    | true =>
      rcases hi : i 0 with _ | _ | _
      · simpa using read_update (Nat.div_lt_of_lt_mul h)
      · simp [read_zero]
      · simpa [read_full] using read_update (i := fun p => i p.succ) (S := fun p => S p.succ) (show 2 ^ 2 ^ n - 1 < 2 ^ 2 ^ n by omega)

/-- The table `s` is right: for every group that is not empty it gives the latest value. -/
def Shows (s : Nat) (a : Fin n → Bool) (time : Fin n → Nat) : Prop := s < 2 ^ 2 ^ n ∧ ∀ S q, S q = true → Latest a time S (read s S)
/-- A group has only one latest value. -/
theorem latest_unique {a S : Fin n → Bool} {time : Fin n → Nat} {v w : Bool} : Latest a time S v → Latest a time S w → v = w := by
  rintro ⟨q, hq, rfl, h⟩ ⟨r, hr, rfl, h'⟩
  have h := h r hr; have h' := h' q hq
  revert h h'; cases a q <;> cases a r <;> simp <;> omega
/-- A right table is all that a phase needs to know about the inputs. -/
theorem Shows.seen {s : Nat} {a : Fin n → Bool} {time : Fin n → Nat} (h : Shows s a time) : latest a time = seen s := by
  funext S v; simp only [latest, Search.seen]
  by_cases e : ∃ q, S q = true
  · obtain ⟨q, hq⟩ := e
    have l := h.2 S q hq
    by_cases c : read s S = v
    · rw [if_pos (c ▸ l), if_pos c]
    · rw [if_neg fun l' => c (latest_unique l l'), if_neg c]
  · have : count S = 0 := count_zero.2 fun q => by simpa using fun h => e ⟨q, h⟩
    simp [this]
/-- The table stays right if the new inputs are later than all inputs that are kept. -/
theorem Shows.step {s T : Nat} {a : Fin n → Bool} {time : Fin n → Nat} {i : Fin n → Vote} (h : Shows s a time) (old : ∀ p, i p = none → time p < T) :
    Shows (update s i) (fun p => (i p).getD (a p)) fun p => if i p = none then time p else T := by
  refine ⟨update_lt h.1, fun S q hq => ?_⟩
  have up := read_update (i := i) (S := S) h.1
  by_cases zero : ∃ r, S r = true ∧ i r = some false
  · obtain ⟨r, hr, e⟩ := zero
    rw [show read (update s i) S = false from Bool.eq_false_iff.2 fun h => (up.1 h).1 r hr e]
    exact ⟨r, hr, by simp [e], fun t _ => by by_cases c : i t = none <;> simp [c, e, old]⟩
  have zero : ∀ r, S r = true → i r ≠ some false := fun r hr e => zero ⟨r, hr, e⟩
  by_cases one : ∃ r, S r = true ∧ i r = some true
  · rw [up.2 ⟨zero, .inl one⟩]
    obtain ⟨r, hr, e⟩ := one
    refine ⟨r, hr, by simp [e], fun t ht => ?_⟩
    have := zero t ht
    rcases c : i t with _ | _ | _ <;> simp_all
  · have kept : ∀ r, S r = true → i r = none := fun r hr => by
      rcases c : i r with _ | _ | _
      · rfl
      · exact absurd c (zero r hr)
      · exact absurd ⟨r, hr, c⟩ one
    have same : read (update s i) S = read s S := Bool.eq_iff_iff.2 (up.trans ⟨fun h => h.2.resolve_left one, fun h => ⟨zero, .inr h⟩⟩)
    obtain ⟨r, hr, e, l⟩ := h.2 S q hq
    exact ⟨r, hr, by simp [kept r hr, e, same], fun t ht => by simpa [kept r hr, kept t ht, same] using l t ht⟩
/-- A right table for the start. -/
theorem Shows.start (a : Fin n → Bool) : Shows (update 0 fun p => some (a p)) a fun _ => 0 := by
  have zero : Shows 0 (fun _ : Fin n => false) fun _ => 0 := ⟨Nat.two_pow_pos _, fun S q hq => ⟨q, hq, by simp [read_zero], by simp [read_zero]⟩⟩
  simpa using zero.step (T := 0) (i := fun p => some (a p)) (by simp)

/-! ### The search

Lists of tables are given: `R none` with all that can occur, and `R (some v)` with those that can occur after somebody decided `v`. What is checked is that nothing leads out of them. -/

/-- Can somebody decide `v`, if `cs` has all possible decisions? -/
def brings (cs : List (Fin n → Vote)) (v : Bool) : Bool := cs.any fun c => (List.finRange n).any fun p => c p == some v
/-- `R none` has the tables of all inputs at the start. -/
def begins (n : Nat) (R : Vote → List Nat) : Bool := (groups n).all fun a => (R none).contains (update 0 fun p => some (a p))
/-- From each listed table, phase `A` is tried with every leader and every group that may be heard. The next table must be in the same list.
If somebody can decide `v`, then nobody can decide `!v` in this phase or has done so before, and the next table is in `R (some v)`. -/
def closed (d n : Nat) (R : Vote → List Nat) (A : Stage) : Bool :=
  votes.all fun m => (R m).all fun s => (List.finRange n).all fun l => (outs d n l A (seen s)).all fun o =>
    (R m).contains (update s o.1) && [false, true].all fun v => !brings o.2 v || (m != some (!v) && !brings o.2 (!v) && (R (some v)).contains (update s o.1))
/-- From every table in `R none`, phase `A` makes everybody decide, whoever leads and whatever is heard. -/
def finishes (d n : Nat) (R : Vote → List Nat) (A : Stage) : Bool :=
  (R none).all fun s => (List.finRange n).all fun l => (outs d n l A (seen s)).all fun o => o.2.all fun c => (List.finRange n).all fun p => c p != none

/-- A decision that somebody makes is one that somebody can make. -/
theorem brings_of {cs : List (Fin n → Vote)} {c : Fin n → Vote} {p : Fin n} {v : Bool} (hc : c ∈ cs) (h : c p = some v) : brings cs v = true :=
  List.any_eq_true.2 ⟨c, hc, List.any_eq_true.2 ⟨p, mem_machines p, by simp [h]⟩⟩
/-- What `closed` says about one way to run the phase. -/
theorem closed_step {R : Vote → List Nat} {A : Stage} (h : closed d n R A = true) {m : Vote} {s : Nat} (hs : s ∈ R m) {i : Fin n → Vote} {cs : List (Fin n → Vote)}
    (o : (i, cs) ∈ outs d n l A (seen s)) : update s i ∈ R m ∧ ∀ v, brings cs v = true → m ≠ some (!v) ∧ brings cs (!v) = false ∧ update s i ∈ R (some v) := by
  simp only [closed, List.all_eq_true] at h
  have h := h m (mem_votes m) s hs l (mem_machines l) _ o
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
  exact ⟨h.1, fun v hv => by simpa [hv, and_assoc] using h.2 v (by cases v <;> simp)⟩

variable {R : Vote → List Nat} {A : Nat → Stage}
/-- No timestamp lies in the future. -/
theorem time_le (r : LedRun d n true A) : ∀ t p, r.time t p ≤ t
  | 0, p => by simp [r.start]
  | t + 1, p => by obtain ⟨i, -, h⟩ := r.step t; have := time_le r t p; rw [(h p).2]; split <;> omega
/-- Each phase of a run is one of those that the search tries. -/
theorem found (r : LedRun d n true A) {t s : Nat} (h : Shows s (r.input t) (r.time t)) :
    ∃ i cs, (i, cs) ∈ outs d n (r.leader t) (A t) (seen s) ∧ r.decide t ∈ cs ∧ Shows (update s i) (r.input (t + 1)) (r.time (t + 1)) := by
  obtain ⟨i, run, new⟩ := r.step t
  obtain ⟨cs, o, hc⟩ := mem_outs run
  refine ⟨i, cs, by simpa [inputs, h.seen] using o, hc, ?_⟩
  rw [show r.input (t + 1) = _ from funext fun p => (new p).1, show r.time (t + 1) = _ from funext fun p => (new p).2]
  exact h.step fun p _ => Nat.lt_succ_of_le (time_le r t p)
/-- At every time of a run, a right table is in the lists. -/
theorem follows (b : begins n R = true) (h : ∀ t, closed d n R (A t) = true) (r : LedRun d n true A) : ∀ t,
    ∃ s, Shows s (r.input t) (r.time t) ∧ s ∈ R none ∧ ∀ v k p, k < t → r.decide k p = some v → s ∈ R (some v)
  | 0 => ⟨_, by rw [show r.time 0 = fun _ => 0 from funext r.start]; exact .start _, by simpa using List.all_eq_true.1 b _ (mem_groups (r.input 0)), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | t + 1 => by
    obtain ⟨s, right, hs, dec⟩ := follows b h r t
    obtain ⟨i, cs, o, hc, right⟩ := found r right
    refine ⟨_, right, (closed_step (h t) hs o).1, fun v k p hk e => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact (closed_step (h t) (dec v k p hk e) o).1
    · exact ((closed_step (h k) hs o).2 v (brings_of hc e)).2.2
/-- Once `v` has been decided, `!v` is not. -/
theorem no_clash (b : begins n R = true) (h : ∀ t, closed d n R (A t) = true) (r : LedRun d n true A) {k t : Nat} (hk : k ≤ t) {p q : Fin n} {v : Bool}
    (hv : r.decide k p = some v) (hw : r.decide t q = some (!v)) : False := by
  obtain ⟨s, right, hs, dec⟩ := follows b h r t
  obtain ⟨i, cs, o, hc, -⟩ := found r right
  rcases Nat.lt_or_eq_of_le hk with hk | rfl
  · simpa using ((closed_step (h t) (dec v k p hk hv) o).2 _ (brings_of hc hw)).1
  · simpa [brings_of hc hw] using ((closed_step (h k) hs o).2 _ (brings_of hc hv)).2.1
/-- **If nothing leads out of the lists, and some phase makes everybody decide, then the algorithm solves consensus** with `n` machines. -/
theorem solves (b : begins n R = true) (h : ∀ t, closed d n R (A t) = true) {T : Nat} (e : finishes d n R (A T) = true) : LedSolves d n true A := by
  constructor
  · rintro ⟨r, t, p, s, q, h0, h1⟩
    exact (Nat.le_total t s).elim (no_clash b h r · h0 h1) (no_clash b h r · h1 h0)
  · rintro ⟨r, p, hp⟩
    obtain ⟨s, right, hs, -⟩ := follows b h r T
    obtain ⟨i, cs, o, hc, -⟩ := found r right
    simp only [finishes, List.all_eq_true] at e
    simpa [hp] using e s hs _ (mem_machines _) _ o _ hc p (mem_machines p)

end Machines.Search
