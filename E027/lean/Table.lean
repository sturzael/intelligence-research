import Cutoff
/-!
A check that Lean's kernel can run. Everything that `n` machines can do in one phase is written out as a table, and the answer is read off the table.
This works for every algorithm in the language. Published.lean applies it. Lean 4.24.0, no Mathlib.
-/
namespace Machines
variable {α : Type} {d n : Nat}

/-! ### Everything that can happen in one phase

Each theorem `mem_…` says that nothing is missing from the list defined above it. -/

/-- All ways to give each of `n` machines one item of `l`. -/
def each (l : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun p => p.elim0]
  | n + 1 => l.flatMap fun a => (each l n).map fun f => Fin.cases a f
theorem mem_each {l : List α} : ∀ {n : Nat} {f : Fin n → α}, (∀ p, f p ∈ l) → f ∈ each l n
  | 0, _, _ => List.mem_singleton.2 (funext fun p => p.elim0)
  | _ + 1, f, h => List.mem_flatMap.2 ⟨f 0, h 0, List.mem_map.2 ⟨_, mem_each fun p => h p.succ, funext fun p => Fin.cases rfl (fun _ => rfl) p⟩⟩

/-- All pairs from two lists. -/
def pairs (l m : List α) : List (α × α) := l.flatMap fun a => m.map fun b => (a, b)
theorem mem_pairs {l m : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ m) : (a, b) ∈ pairs l m := List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩

/-- All that a machine can hold in one field. -/
def votes : List Vote := [none, some false, some true]
theorem mem_votes : ∀ u, u ∈ votes
  | none | some false | some true => by simp [votes]

instance (G : Guard) (h : Bool → Nat) (v : Bool) : Decidable (G.allows d n h v) := by
  unfold Guard.allows; cases G.pred <;> infer_instance
instance (G : Guard) (h : Bool → Nat) : ∀ u, Decidable (G.gives d n h u)
  | some v => inferInstanceAs (Decidable (G.allows d n h v))
  | none => inferInstanceAs (Decidable (∀ v, ¬ G.allows d n h v))

/-- All numbers of zeros, ones and blanks that one machine can hear when field `x` is sent. -/
def tallies (d : Nat) (w : Net) (x : Fin n → Vote) : List Tally :=
  (List.range (num x (some false) + 1)).flatMap fun f => (List.range (num x (some true) + 1)).flatMap fun t =>
    ((List.range (num x none + 1)).map fun b => ⟨f, t, b⟩).filter fun r => w.hear.all fun c => c * n < d * (r.f + r.t + r.b)
theorem mem_tallies {w : Net} {x : Fin n → Vote} {r : Tally} (ok : r.ok d n w x) : r ∈ tallies d w x := by
  obtain ⟨f, t, b, c⟩ := ok
  simp only [tallies, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨r.f, by omega, r.t, by omega, ⟨r.b, by omega, rfl⟩, by cases e : w.hear <;> simp; exact c _ e⟩

/-- All results of a round in which a machine that heard `r` can write any `u` from `all` with `may r u`. -/
def results (d : Nat) (w : Net) (x : Fin n → Vote) (all : List α) (may : Tally → α → Bool) : List (Fin n → α) :=
  if w.same then (tallies d w x).flatMap fun r => each (all.filter (may r)) n
  else each (all.filter fun u => (tallies d w x).any fun r => may r u) n
theorem mem_results (hn : 0 < n) {w : Net} {x : Fin n → Vote} {all : List α} {may : Tally → α → Bool} {y : Fin n → α} {r : Fin n → Tally}
    (ok : ∀ p, (r p).ok d n w x) (same : w.same = true → ∀ p q, r p = r q) (h : ∀ p, y p ∈ all ∧ may (r p) (y p)) : y ∈ results d w x all may := by
  unfold results; split
  · next s => exact List.mem_flatMap.2 ⟨_, mem_tallies (ok ⟨0, hn⟩), mem_each fun p => List.mem_filter.2 (same s _ p ▸ h p)⟩
  · exact mem_each fun p => List.mem_filter.2 ⟨(h p).1, List.any_eq_true.2 ⟨_, mem_tallies (ok p), (h p).2⟩⟩

/-- All results of a round that fills one field. -/
def roundResults (d : Nat) (w : Net) (G : Guard) (x : Fin n → Vote) : List (Fin n → Vote) := results d w x votes fun r u => G.gives d n r.votes u
theorem mem_roundResults (hn : 0 < n) {w : Net} {G : Guard} {x y : Fin n → Vote} (h : round d n w G x y) : y ∈ roundResults d w G x := by
  obtain ⟨r, ok, same, h⟩ := round2_iff.1 (round_iff.1 h)
  exact mem_results hn ok same fun p => ⟨mem_votes _, decide_eq_true (h p).1⟩

/-- All results of a chain of rounds. -/
def Path.results (d : Nat) : Path → (Fin n → Vote) → List (Fin n → Vote)
  | last w G, x => roundResults d w G x
  | more w G rest, x => (roundResults d w G x).flatMap (rest.results d)
theorem Path.mem_results (hn : 0 < n) : ∀ (P : Path) {x y : Fin n → Vote}, P.run d n x y → y ∈ P.results d x
  | last _ _, _, _, h => mem_roundResults hn h
  | more _ _ rest, _, _, ⟨_, h, k⟩ => List.mem_flatMap.2 ⟨_, mem_roundResults hn h, rest.mem_results hn k⟩

/-- All results at one end of a phase. If no rounds are left, the only result is `stop`. -/
def endResults (d : Nat) (a : Option Path) (x stop : Fin n → Vote) : List (Fin n → Vote) := match a with | none => [stop] | some P => P.results d x
theorem mem_endResults (hn : 0 < n) {x stop i : Fin n → Vote} : ∀ {a : Option Path}, (match a with | none => i = stop | some P => P.run d n x i) → i ∈ endResults d a x stop
  | none, h => List.mem_singleton.2 h
  | some P, h => P.mem_results hn h

/-- All pairs of new inputs and decisions that a phase can write. -/
def Phase.results (d : Nat) : Phase → (Fin n → Vote) → List ((Fin n → Vote) × (Fin n → Vote))
  | stem w G rest, x => (roundResults d w G x).flatMap (rest.results d)
  | fork w G H a b, x => (Machines.results d w x (pairs votes votes) fun r u => G.gives d n r.votes u.1 ∧ H.gives d n r.votes u.2).flatMap fun u =>
      let y := fun p => (u p).1; let z := fun p => (u p).2
      pairs (endResults d a y y) (endResults d b z z)
  | apart a b, x => pairs (endResults d a x fun _ => none) (endResults d b x fun _ => none)
theorem Phase.mem_results (hn : 0 < n) : ∀ (P : Phase) {x i c : Fin n → Vote}, P.run d n x i c → (i, c) ∈ P.results d x
  | stem _ _ rest, _, _, _, ⟨_, h, k⟩ => List.mem_flatMap.2 ⟨_, mem_roundResults hn h, rest.mem_results hn k⟩
  | fork _ _ _ _ _, _, _, _, ⟨y, z, h, ha, hb⟩ =>
    have ⟨_, ok, same, h⟩ := round2_iff.1 h
    List.mem_flatMap.2 ⟨fun p => (y p, z p), Machines.mem_results hn ok same fun p => ⟨mem_pairs (mem_votes _) (mem_votes _), decide_eq_true (h p)⟩,
      mem_pairs (mem_endResults hn ha) (mem_endResults hn hb)⟩
  | apart _ _, _, _, _, ⟨ha, hb⟩ => mem_pairs (mem_endResults hn ha) (mem_endResults hn hb)

/-! ### The check -/

/-- The inputs of all machines, read as a binary number. -/
def code (a : Fin n → Bool) : Nat := (List.ofFn a).foldl (fun k b => 2 * k + b.toNat) 0
/-- One thing that can happen in a phase: the inputs before and after it, and what each machine decides, if anything. -/
structure Row where
  old : Nat
  new : Nat
  decided : List Vote
/-- Everything that `n` machines can do in a phase from the list `L`, from any inputs. -/
def table (d n : Nat) (L : List Phase) : List Row :=
  (each [false, true] n).flatMap fun a => L.flatMap fun P => (P.results d (full a)).map fun o => ⟨code a, code (next a o.1), List.ofFn o.2⟩
/-- The inputs after these rows, each once. -/
def after (rows : List Row) : List Nat := (rows.map Row.new).foldr List.insert []
theorem mem_after {r : Row} : ∀ {rows : List Row}, r ∈ rows → r.new ∈ after rows
  | _ :: _, .head _ => List.mem_insert_iff.2 (.inl rfl)
  | _ :: _, .tail _ h => List.mem_insert_iff.2 (.inr (mem_after h))

/-- The check, for algorithms with phases from `L`. `locked v`: inputs that can follow a decision for `v`. Every phase leads from them to them again, and nobody decides `!v` there or later.
`level`: inputs that can follow a phase from `first`. Every phase leads from them to them again, and a phase from `second` makes everybody decide. -/
def Checked (d n : Nat) (L first second : List Phase) : Prop :=
  let locked (v : Bool) := after ((table d n L).filter fun r => some v ∈ r.decided)
  let level := after (table d n first)
  (∀ r ∈ table d n L, (∀ v, some v ∈ r.decided ∨ r.old ∈ locked v → r.new ∈ locked v ∧ some (!v) ∉ r.decided) ∧ (r.old ∈ level → r.new ∈ level)) ∧
  ∀ r ∈ table d n second, r.old ∈ level → none ∉ r.decided
instance {L first second : List Phase} : Decidable (Checked d n L first second) := by unfold Checked; infer_instance

/-- **If the check succeeds, `n` machines solve consensus**, provided that some phase is from `first` and a later one from `second`. -/
theorem Checked.solves {A : Nat → Phase} {L first second : List Phase} (h : Checked d n L first second) (hn : 0 < n)
    (all : ∀ t, A t ∈ L) (good : ∃ t s, t < s ∧ A t ∈ first ∧ A s ∈ second) : Solves d n A := by
  obtain ⟨step, stop⟩ := h
  have row (r : Run d n A) (t) {M} (m : A t ∈ M) : ⟨code (r.input t), code (r.input (t + 1)), List.ofFn (r.decide t)⟩ ∈ table d n M := by
    obtain ⟨i, h, e⟩ := r.step t
    rw [show r.input (t + 1) = next (r.input t) i from funext e]
    exact List.mem_flatMap.2 ⟨_, mem_each fun p => by cases r.input t p <;> simp, List.mem_flatMap.2 ⟨_, m,
      List.mem_map_of_mem (f := fun o => Row.mk _ (code (next _ o.1)) (List.ofFn o.2)) ((A t).mem_results hn h)⟩⟩
  have says (r : Run d n A) {t p u} (h : r.decide t p = u) : u ∈ List.ofFn (r.decide t) := List.mem_ofFn.2 ⟨p, h⟩
  have never (r : Run d n A) {v t p} (h : r.decide t p = some v) (k q) : r.decide (t + k) q ≠ some !v := by
    suffices some v ∈ List.ofFn (r.decide (t + k)) ∨ code (r.input (t + k)) ∈ _ from fun g => ((step _ (row r _ (all _))).1 v this).2 (says r g)
    induction k with
    | zero => exact .inl (says r h)
    | succ k ih => exact .inr ((step _ (row r _ (all _))).1 v ih).1
  constructor
  · rintro ⟨r, t, p, s, q, h0, h1⟩
    rcases Nat.le_total t s with l | l <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    · exact never r h0 k q h1
    · exact never r h1 k p h0
  · rintro ⟨r, p, h⟩
    obtain ⟨t, s, l, ht, hs⟩ := good
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    refine stop _ (row r _ hs) ?_ (says r (h _))
    clear hs l
    induction k with
    | zero => exact mem_after (row r t ht)
    | succ k ih => exact (step _ (row r _ (all _))).2 ih

/-- An algorithm is legal if all its phases come from a list that follows the rules. -/
theorem Legal.of_list {A : Nat → Phase} {L : List Phase} (fits : ∀ P ∈ L, P.fits d true) (ordered : ∀ P ∈ L, ∀ Q ∈ L, ∀ G ∈ P.guards, ∀ H ∈ Q.guards, G.le H ∨ H.le G)
    (all : ∀ t, A t ∈ L) : Legal d A := ⟨fun t => fits _ (all t), fun s t G H hG hH => ordered _ (all s) _ (all t) G hG H hH⟩
end Machines
