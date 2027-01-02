import Cutoff
/-!
A program that settles algorithms of the language, and the proof that its answers are right. Lean 4.24.0, no Mathlib.

An algorithm is given by a finite list of phases that are run once (`start`) and a finite list of phases that are then run for ever (`loop`).
`settles d start loop` looks at `d + 1` machines only. If it says yes, the algorithm solves consensus with every number of machines (`settles_sound`).
If it says no, the algorithm breaks a rule of the language or really fails with `d + 1` machines (`settles_iff`).

How it works: all machines are alike, and what a machine may write depends only on how many zeros, ones and blanks it heard.
So it is enough to follow machine 0 and to count how many of the other machines hold what. Then a phase has only `2(d + 1)` different inputs.
For each of them the program lists all outcomes of the phase. What is left is a search in a finite graph.
-/
namespace Machines
variable {α β : Type} {d n t : Nat} {w : Net} {G H : Guard} {start loop : List Phase}

/-- A phase in which nothing happens. -/
def idle : Phase := .apart none none
/-- Runs the phases of `start` once and then those of `loop` for ever. If `loop` is empty, nothing happens after `start`. -/
def forever (start loop : List Phase) (t : Nat) : Phase :=
  if t < start.length then start.getD t idle else loop.getD ((t - start.length) % loop.length) idle

/-! ### All machines are alike -/
section
variable {σ : Fin n → Fin n} {x y z i c : Fin n → Vote}

/-- Counting does not depend on the order of the machines. `σ` swaps machines in pairs. -/
theorem count_swap (h : ∀ p, σ (σ p) = p) (P : Fin n → Bool) : count (fun p => P (σ p)) = count P := by
  have all p : p ∈ List.finRange n := List.mem_ofFn.2 ⟨p, rfl⟩
  have once : (List.finRange n).Nodup := List.pairwise_iff_getElem.2 fun i j _ _ h => by simp; omega
  have once' : ((List.finRange n).map σ).Nodup := List.pairwise_map.2 (once.imp fun {p q} ne e => ne (by rw [← h p, e, h]))
  have same : ((List.finRange n).map σ).Perm (List.finRange n) := List.perm_iff_count.2 fun p => by rw [once.count, once'.count, if_pos (all p), if_pos (List.mem_map.2 ⟨_, all _, h p⟩)]
  have := same.countP_eq P; rwa [List.countP_map] at this
/-- A round still works after a swap. -/
theorem round2.swap (h : ∀ p, σ (σ p) = p) (r : round2 d n w G H x y z) : round2 d n w G H (fun p => x (σ p)) (fun p => y (σ p)) fun p => z (σ p) := by
  obtain ⟨r, ok, same, g⟩ := round2_iff.1 r
  have e u : num (fun p => x (σ p)) u = num x u := count_swap h fun p => x p == u
  exact round2_iff.2 ⟨fun p => r (σ p), fun p => by simpa [Tally.ok, e] using ok (σ p), fun s p q => same s _ _, fun p => g (σ p)⟩
/-- So does a path. -/
theorem Path.swap (h : ∀ p, σ (σ p) = p) (P : Path) (r : P.run d n x y) : P.run d n (fun p => x (σ p)) fun p => y (σ p) := by
  induction P generalizing x with
  | last w G => exact round_iff.2 ((round_iff.1 r).swap h)
  | more w G rest ih => obtain ⟨z, r, s⟩ := r; exact ⟨_, round_iff.2 ((round_iff.1 r).swap h), ih s⟩
/-- So does a phase. -/
theorem Phase.swap (h : ∀ p, σ (σ p) = p) (A : Phase) (r : A.run d n x i c) : A.run d n (fun p => x (σ p)) (fun p => i (σ p)) fun p => c (σ p) := by
  induction A generalizing x with
  | stem w G rest ih => obtain ⟨y, r, s⟩ := r; exact ⟨_, round_iff.2 ((round_iff.1 r).swap h), ih s⟩
  | fork w G H a b =>
    obtain ⟨y, z, r, ri, rc⟩ := r; refine ⟨_, _, r.swap h, ?_, ?_⟩
    · cases a with | none => cases ri; rfl | some P => exact P.swap h ri
    · cases b with | none => cases rc; rfl | some P => exact P.swap h rc
  | apart a b =>
    obtain ⟨ri, rc⟩ := r; refine ⟨?_, ?_⟩
    · cases a with | none => cases ri; rfl | some P => exact P.swap h ri
    · cases b with | none => cases rc; rfl | some P => exact P.swap h rc
/-- If some machine can wait for ever, then machine 0 can. -/
theorem Hangs.zero {A : Nat → Phase} (h : Hangs d (n + 1) A) : ∃ r : Run d (n + 1) A, ∀ t, r.decide t 0 = none := by
  obtain ⟨r, p, hp⟩ := h
  let σ (q : Fin (n + 1)) := if q = 0 then p else if q = p then 0 else q
  have hσ q : σ (σ q) = q := by simp only [σ]; split <;> (try split) <;> (try split) <;> simp_all
  exact ⟨⟨fun t q => r.input t (σ q), fun t q => r.decide t (σ q), fun t => have ⟨_, h, e⟩ := r.step t; ⟨_, (A t).swap hσ h, fun q => e (σ q)⟩⟩, fun t => hp t⟩
end

namespace Checker

/-! ### Sets of numbers, kept as the bits of one number -/

/-- A list without its repeats. -/
def once [BEq α] (L : List α) : List α := L.foldr List.insert []
/-- It has the same members. -/
theorem mem_once [BEq α] [LawfulBEq α] {x : α} {L : List α} : x ∈ once L ↔ x ∈ L := by induction L <;> simp_all [once]
/-- The union of the sets `f x`. -/
def union (L : List α) (f : α → Nat) : Nat := L.foldr (fun x Y => f x ||| Y) 0
/-- Its members are those of the sets. -/
theorem mem_union {L : List α} {f : α → Nat} {s : Nat} : (union L f).testBit s = true ↔ ∃ x ∈ L, (f x).testBit s = true := by induction L <;> simp_all [union]
/-- Two sets with a common member. -/
theorem and_ne_zero {X Y : Nat} : (X &&& Y != 0) = true ↔ ∃ s, X.testBit s = true ∧ Y.testBit s = true := by
  rw [bne_iff_ne]; constructor
  · intro h; obtain ⟨s, h⟩ := Nat.exists_testBit_of_ne_zero h; exact ⟨s, by simpa using h⟩
  · rintro ⟨s, hx, hy⟩ h; have := congrArg (·.testBit s) h; simp [hx, hy] at this

/-- All sums of a member of `X` and, for each of `n` machines, a member of `L`. -/
def sums (L : List Nat) : Nat → Nat → Nat
  | 0, X => X
  | n + 1, X => sums L n (union L (X <<< ·))
/-- The order of the machines does not matter. -/
theorem sums_comm (L M : List Nat) (X : Nat) : sums M n (union L (X <<< ·)) = union L (sums M n X <<< ·) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [sums, sums, ← ih]; congr 1
    refine Nat.eq_of_testBit_eq fun s => Bool.eq_iff_iff.2 ?_
    simp only [mem_union, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    constructor <;> rintro ⟨l, hl, le, m, hm, le', h⟩ <;> exact ⟨m, hm, by omega, l, hl, by omega, by rwa [Nat.sub_right_comm]⟩
/-- The sum over all machines. -/
def total : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, g => g 0 + total fun p => g p.succ
/-- All sums if each of `f` machines adds a member of `L false` and each of `t` machines a member of `L true`. -/
def totals (L : Bool → List Nat) (f t : Nat) : Nat := sums (L false) f (sums (L true) t 1)
/-- These are the sums that the machines can reach together if machine `p`, with input `a p`, adds some member of `L (a p)`. -/
theorem mem_totals {L : Bool → List Nat} (a : Fin n → Bool) {s : Nat} :
    (totals L (num (full a) (some false)) (num (full a) (some true))).testBit s = true ↔ ∃ g : Fin n → Nat, (∀ p, g p ∈ L (a p)) ∧ total g = s := by
  suffices ∀ X, (sums (L false) (num (full a) (some false)) (sums (L true) (num (full a) (some true)) X)).testBit s = true ↔
      ∃ g : Fin n → Nat, (∀ p, g p ∈ L (a p)) ∧ total g ≤ s ∧ X.testBit (s - total g) = true by
    rw [totals, this]; simp only [Nat.testBit_one_eq_true_iff_self_eq_zero]
    exact ⟨fun ⟨g, h, le, e⟩ => ⟨g, h, by omega⟩, fun ⟨g, h, e⟩ => ⟨g, h, by omega⟩⟩
  induction n with
  | zero => intro X; simpa [num, count, sums, total] using fun _ => ⟨fun _ => 0, nofun⟩
  | succ n ih =>
    intro X
    have step : sums (L false) (num (full a) (some false)) (sums (L true) (num (full a) (some true)) X) =
        sums (L false) (num (full fun p => a p.succ) (some false)) (sums (L true) (num (full fun p => a p.succ) (some true)) (union (L (a 0)) (X <<< ·))) := by
      simp only [num, count_succ, full]; cases a 0 <;> simp [Nat.add_comm 1, sums, sums_comm]
    rw [step, ih]
    simp only [mem_union, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    constructor
    · rintro ⟨g, h, le, l, hl, le', x⟩
      rw [Nat.sub_sub, Nat.add_comm] at x; refine ⟨Fin.cases l g, fun p => Fin.cases hl h p, ?_⟩
      exact ⟨show l + total g ≤ s by omega, x⟩
    · rintro ⟨g, h, le, x⟩
      rw [total] at le x; exact ⟨_, fun p => h p.succ, by omega, _, h 0, by omega, by rwa [Nat.sub_sub, Nat.add_comm]⟩

/-- Two digits can be read off from their number. -/
theorem digits {B r u r' u' : Nat} (h : r < B) (h' : r' < B) (e : r + B * u = r' + B * u') : r = r' ∧ u = u' := by
  have m := congrArg (· % B) e; have q := congrArg (· / B) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at m
  simp only [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, Nat.div_eq_of_lt h', Nat.zero_add] at q
  exact ⟨m, q⟩
/-- Two sums can be kept in one number. -/
theorem total_pair (B : Nat) (f g : Fin n → Nat) : total (fun p => f p + B * g p) = total f + B * total g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Nat.mul_add]; omega

/-! ### Fields as numbers -/

/-- A vote as a number. -/
def weight (d : Nat) : Vote → Nat
  | none => 0
  | some false => 1
  | some true => d + 2
/-- A field as one number. It tells how many machines hold 0, 1 and nothing, but not which ones. -/
def code (d : Nat) (x : Fin n → Vote) : Nat := total fun p => weight d (x p)
/-- Its digits are the number of zeros and the number of ones. -/
theorem code_eq (x : Fin n → Vote) : code d x = num x (some false) + (d + 2) * num x (some true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih fun p => x p.succ
    simp only [code, num, total, count_succ, Nat.mul_add] at *
    rw [this]; rcases x 0 with _ | _ | _ <;> simp [weight] <;> omega
/-- With at most `d + 1` machines both can be read off. -/
theorem code_digits (hn : n ≤ d + 1) (x : Fin n → Vote) : code d x % (d + 2) = num x (some false) ∧ code d x / (d + 2) = num x (some true) := by
  have h : num x (some false) < d + 2 := by have := num_le x (some false); omega
  rw [code_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h]; simp
/-- All codes of fields of `d` machines. -/
def codes (d : Nat) : List Nat := (List.range (d + 1)).flatMap fun t => (List.range (d + 1 - t)).map fun f => f + (d + 2) * t
/-- None is missing. -/
theorem mem_codes (x : Fin d → Vote) : code d x ∈ codes d := by
  have := num_sum x
  simp only [codes, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨num x (some true), by omega, num x (some false), by omega, (code_eq x).symm⟩
/-- All are small. -/
theorem codes_lt {s : Nat} (h : s ∈ codes d) : s < (d + 2) * (d + 2) := by
  simp only [codes, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨t, ht, f, hf, rfl⟩ := h
  exact Nat.lt_of_lt_of_le (show _ < (d + 2) * (t + 1) by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left _ (by omega))

/-- How a field looks to machine 0: its own value, and the code of what the other `d` machines hold. -/
abbrev Look := Vote × Nat
/-- The look of a field. -/
def look (x : Fin (d + 1) → Vote) : Look := (x 0, code d fun p => x p.succ)
/-- The code of the whole field, from its look. -/
def whole (d : Nat) (U : Look) : Nat := weight d U.1 + U.2

/-! ### What all machines can write together -/

/-- One of the menus is offered, and every machine takes something from it. -/
def Offers (Ms : List (List α)) (m : Fin n → α) : Prop := ∃ M ∈ Ms, ∀ p, m p ∈ M
/-- All that the other `d` machines can add up to if they take from the menu `M`, and a machine with input `o` that takes `m` adds `h o m`. `V` is the look of the inputs. -/
def others (d : Nat) (V : Look) (M : List α) (h : Vote → α → Nat) : Nat := totals (fun o => M.map (h (some o))) (V.2 % (d + 2)) (V.2 / (d + 2))
/-- A choice for machine 0 and a sum of the others come from a choice for all machines, and the other way round. -/
theorem mem_others {Ms : List (List α)} {h : Vote → α → Nat} {Q : α → Nat → Prop} (a : Fin (d + 1) → Bool) :
    (∃ M ∈ Ms, ∃ m₀ ∈ M, ∃ s, (others d (look (full a)) M h).testBit s = true ∧ Q m₀ s) ↔ ∃ m : Fin (d + 1) → α, Offers Ms m ∧ Q (m 0) (total fun p => h (full a p.succ) (m p.succ)) := by
  have bits M s : (others d (look (full a)) M h).testBit s = true ↔ ∃ g : Fin d → Nat, (∀ p, g p ∈ M.map (h (full a p.succ))) ∧ total g = s := by
    rw [others, look, (code_digits (Nat.le_succ d) _).1, (code_digits (Nat.le_succ d) _).2]; exact mem_totals fun p => a p.succ
  simp only [bits]
  constructor
  · rintro ⟨M, hM, m₀, h₀, _, ⟨g, hg, rfl⟩, q⟩
    obtain ⟨m, hm⟩ := Classical.skolem.1 fun p => List.mem_map.1 (hg p)
    obtain rfl : _ = g := funext fun p => (hm p).2
    exact ⟨Fin.cases (motive := fun _ => α) m₀ m, ⟨M, hM, fun p => Fin.cases h₀ (fun p => (hm p).1) p⟩, q⟩
  · rintro ⟨m, ⟨M, hM, hm⟩, q⟩; exact ⟨M, hM, m 0, hm 0, _, ⟨_, fun p => List.mem_map_of_mem (hm p.succ), rfl⟩, q⟩

/-- All looks of a field if every machine takes some `m` from a menu and writes `f o m`, where `o` is its input. `V` is the look of the inputs. -/
def spread (d : Nat) (V : Look) (Ms : List (List α)) (f : Vote → α → Vote) : List Look :=
  Ms.flatMap fun M =>
    let X := others d V M fun o m => weight d (f o m)
    M.flatMap fun m => ((codes d).filter X.testBit).map (f V.1 m, ·)
/-- It lists exactly these. -/
theorem mem_spread {Ms : List (List α)} {f : Vote → α → Vote} (a : Fin (d + 1) → Bool) {U : Look} :
    U ∈ spread d (look (full a)) Ms f ↔ ∃ m : Fin (d + 1) → α, Offers Ms m ∧ look (fun p => f (full a p) (m p)) = U := by
  have := mem_others (Ms := Ms) (h := fun o m => weight d (f o m)) (Q := fun m₀ s => (f (full a 0) m₀, s) = U ∧ s ∈ codes d) a
  simp only [spread, List.mem_flatMap, List.mem_map, List.mem_filter, and_comm (a := _ ∈ codes d), and_assoc]
  exact this.trans (exists_congr fun m => and_congr_right fun _ => and_iff_left (mem_codes _))
/-- Everything that `f` can be for a field that is filled from a menu. The inputs play no part, so we may take them to be 0. -/
def results [BEq β] (d : Nat) (Ms : List (List Vote)) (f : Look → β) : List β := once ((spread d (some false, d) Ms fun _ u => u).map f)
/-- It lists exactly this. -/
theorem mem_results [BEq β] [LawfulBEq β] {Ms : List (List Vote)} {f : Look → β} {b : β} : b ∈ results d Ms f ↔ ∃ y : Fin (d + 1) → Vote, Offers Ms y ∧ f (look y) = b := by
  have h0 := num_const (n := d) (some false)
  have h1 : num (fun _ : Fin d => some false) (some true) = 0 := num_zero.2 (by simp)
  have : (some false, d) = look (full fun _ : Fin (d + 1) => false) := by simp [look, code_eq, full, h0, h1]
  simp only [results, mem_once, List.mem_map, this, mem_spread]
  exact ⟨fun ⟨_, ⟨y, h, rfl⟩, e⟩ => ⟨y, h, e⟩, fun ⟨y, h, e⟩ => ⟨_, ⟨y, h, rfl⟩, e⟩⟩

/-! ### One round -/

instance (h : Bool → Nat) (v : Bool) : ∀ G : Guard, Decidable (G.allows d n h v)
  | ⟨_, .any⟩ | ⟨_, .all⟩ | ⟨_, .min⟩ | ⟨_, .most⟩ => inferInstanceAs (Decidable (_ ∧ _))
instance (h : Bool → Nat) : ∀ u, Decidable (G.gives d n h u)
  | some v => inferInstanceAs (Decidable (G.allows d n h v))
  | none => inferInstanceAs (Decidable (∀ v, ¬ G.allows d n h v))

/-- All that a machine can write. -/
def kinds : List Vote := [none, some false, some true]
/-- None is missing. -/
theorem mem_kinds (u : Vote) : u ∈ kinds := by rcases u with _ | _ | _ <;> simp [kinds]
/-- All that a machine can write in two fields. -/
def pairs : List (Vote × Vote) := kinds.flatMap fun u => kinds.map (u, ·)
/-- None is missing. -/
theorem mem_pairs : ∀ m, m ∈ pairs := fun (u, v) => by simp [pairs, mem_kinds]

/-- What a machine can hear of a field with code `s`. Blanks only help to keep a promise, so we may let it hear them all. -/
def hears (d : Nat) (w : Net) (s : Nat) : List Tally :=
  (List.range (s % (d + 2) + 1)).flatMap fun f => ((List.range (s / (d + 2) + 1)).map fun t => ⟨f, t, d + 1 - s % (d + 2) - s / (d + 2)⟩).filter fun r =>
    ∀ c ∈ w.hear, c * (d + 1) < d * (r.f + r.t + r.b)
/-- As far as votes go, it lists exactly this. -/
theorem exists_hears {x : Fin (d + 1) → Vote} (P : (Bool → Nat) → Prop) : (∃ r ∈ hears d w (code d x), P r.votes) ↔ ∃ r : Tally, r.ok d (d + 1) w x ∧ P r.votes := by
  have := num_sum x
  simp only [hears, code_digits (Nat.le_refl _), List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨f, hf, ⟨t, ht, rfl⟩, h⟩, p⟩; exact ⟨_, ⟨by simp only; omega, by simp only; omega, by simp only; omega, h⟩, p⟩
  · rintro ⟨r, ⟨hf, ht, hb, h⟩, p⟩
    exact ⟨⟨r.f, r.t, _⟩, ⟨_, Nat.lt_succ_of_le hf, ⟨_, Nat.lt_succ_of_le ht, rfl⟩, fun c hc => Nat.lt_of_lt_of_le (h c hc) (Nat.mul_le_mul_left d (by simp only; omega))⟩, p⟩

/-- `K` lists the codes of exactly those fields that satisfy `P`. -/
def Lists (K : List Nat) (P : (Fin (d + 1) → Vote) → Prop) : Prop := ∀ s, s ∈ K ↔ ∃ x, P x ∧ code d x = s
/-- One field. -/
theorem lists_one (x : Fin (d + 1) → Vote) : Lists [code d x] (· = x) := fun s => by simp [eq_comm]
/-- The menus of a round that sends a field with a code in `K`. In every run of the round, every machine takes what it likes from one of them.
`all` lists everything that there is to take, and `may h m` says whether a machine that heard `h` may take `m`. -/
def menus [BEq α] (d : Nat) (w : Net) (all : List α) (may : (Bool → Nat) → α → Bool) (K : List Nat) : List (List α) :=
  once (K.flatMap fun s =>
    let R := hears d w s
    if w.same then R.map fun r => all.filter (may r.votes) else [all.filter fun m => R.any (may ·.votes m)])
/-- They offer exactly what the machines can take. -/
theorem offers_menus [BEq α] [LawfulBEq α] {all : List α} (every : ∀ m, m ∈ all) {may : (Bool → Nat) → α → Bool} {K : List Nat} {P : (Fin (d + 1) → Vote) → Prop} (h : Lists K P) {m : Fin (d + 1) → α} :
    Offers (menus d w all may K) m ↔ ∃ x, P x ∧ ∃ r : Fin (d + 1) → Tally, (∀ p, (r p).ok d (d + 1) w x) ∧ (w.same = true → ∀ p q, r p = r q) ∧ ∀ p, may (r p).votes (m p) = true := by
  have key x : Offers (let R := hears d w (code d x); if w.same then R.map fun r => all.filter (may r.votes) else [all.filter fun m => R.any (may ·.votes m)]) m ↔
      ∃ r : Fin (d + 1) → Tally, (∀ p, (r p).ok d (d + 1) w x) ∧ (w.same = true → ∀ p q, r p = r q) ∧ ∀ p, may (r p).votes (m p) = true := by
    cases same : w.same
    · simp [Offers, every, fun p => exists_hears (d := d) (w := w) (x := x) fun h => may h (m p) = true, Classical.skolem, forall_and]
    · have key := exists_hears (d := d) (w := w) (x := x) fun h => ∀ p, may h (m p) = true
      simp only [Offers, if_true, List.mem_map, true_implies]
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, hm⟩
        obtain ⟨r, ok, h⟩ := key.1 ⟨r, hr, fun p => (List.mem_filter.1 (hm p)).2⟩
        exact ⟨fun _ => r, fun _ => ok, fun _ _ => rfl, h⟩
      · rintro ⟨r, ok, e, h⟩
        obtain ⟨r, hr, h⟩ := key.2 ⟨r 0, ok 0, fun p => e p 0 ▸ h p⟩
        exact ⟨_, ⟨r, hr, rfl⟩, fun p => List.mem_filter.2 ⟨every _, h p⟩⟩
  simp only [← key, Offers, menus, mem_once, List.mem_flatMap, h _]
  exact ⟨fun ⟨M, ⟨_, ⟨x, px, rfl⟩, hM⟩, hm⟩ => ⟨x, px, M, hM, hm⟩, fun ⟨x, px, M, hM, hm⟩ => ⟨M, ⟨_, ⟨x, px, rfl⟩, hM⟩, hm⟩⟩
/-- The menus of a round that fills one field. -/
def one (d : Nat) (w : Net) (G : Guard) (K : List Nat) : List (List Vote) := menus d w kinds (fun h u => G.gives d (d + 1) h u) K
/-- They offer exactly what the round can do. -/
theorem offers_one {K : List Nat} {P : (Fin (d + 1) → Vote) → Prop} (h : Lists K P) {y : Fin (d + 1) → Vote} : Offers (one d w G K) y ↔ ∃ x, P x ∧ round d (d + 1) w G x y := by
  simp [one, offers_menus mem_kinds h, round_iff, round2_iff]
/-- The menus of a round that fills two fields. -/
def two (d : Nat) (w : Net) (G H : Guard) (K : List Nat) : List (List (Vote × Vote)) := menus d w pairs (fun h m => G.gives d (d + 1) h m.1 ∧ H.gives d (d + 1) h m.2) K
/-- They offer exactly what the round can do. -/
theorem offers_two {K : List Nat} {P : (Fin (d + 1) → Vote) → Prop} (h : Lists K P) {m : Fin (d + 1) → Vote × Vote} :
    Offers (two d w G H K) m ↔ ∃ x, P x ∧ round2 d (d + 1) w G H x (fun p => (m p).1) fun p => (m p).2 := by
  simp [two, offers_menus mem_pairs h, round2_iff]

/-! ### One phase -/

/-- The codes of all fields that can be filled from a menu. -/
def fills (d : Nat) (Ms : List (List Vote)) : List Nat := results d Ms (whole d)
/-- So these are the codes that the next round starts from. -/
theorem lists_fills {K : List Nat} {P : (Fin (d + 1) → Vote) → Prop} (h : Lists K P) : Lists (fills d (one d w G K)) fun y => ∃ x, P x ∧ round d (d + 1) w G x y :=
  fun _ => by simp only [fills, mem_results, offers_one h]; rfl
/-- The menus for the end of a path that starts from a field with a code in `K`. -/
def ends (d : Nat) : Path → List Nat → List (List Vote)
  | .last w G, K => one d w G K
  | .more w G rest, K => ends d rest (fills d (one d w G K))
/-- They offer exactly what the path can do. -/
theorem offers_ends {K : List Nat} {Q : (Fin (d + 1) → Vote) → Prop} (h : Lists K Q) (P : Path) {y : Fin (d + 1) → Vote} : Offers (ends d P K) y ↔ ∃ x, Q x ∧ P.run d (d + 1) x y := by
  induction P generalizing K Q with
  | last w G => exact offers_one h
  | more w G rest ih => rw [ends, ih (lists_fills h)]; exact ⟨fun ⟨z, ⟨x, px, r⟩, s⟩ => ⟨x, px, z, r, s⟩, fun ⟨x, px, z, r, s⟩ => ⟨z, ⟨x, px, r⟩, s⟩⟩

/-- Inputs are kept where nothing is written. -/
theorem full_next (a : Fin n → Bool) (i : Fin n → Vote) : full (next a i) = fun p => (i p).or (full a p) := funext fun p => by cases h : i p <;> simp [full, next, h]
/-- How the new inputs can look if path `P` writes them. `V` is the look of the old ones. -/
def enter (d : Nat) (V : Look) (P : Path) (K : List Nat) : List Look := once (spread d V (ends d P K) fun o u => u.or o)
/-- It lists exactly this. -/
theorem mem_enter {K : List Nat} {Q : (Fin (d + 1) → Vote) → Prop} (h : Lists K Q) (P : Path) (a : Fin (d + 1) → Bool) {U : Look} :
    U ∈ enter d (look (full a)) P K ↔ ∃ i, (∃ x, Q x ∧ P.run d (d + 1) x i) ∧ look (full (next a i)) = U := by
  simp only [enter, mem_once, mem_spread, full_next, offers_ends h]

/-- Was 0 decided, and was 1? -/
abbrev Memory := Bool × Bool
/-- Was `v` decided? -/
def has (m : Memory) : Bool → Bool | false => m.1 | true => m.2
/-- What the decisions of a phase tell: does machine 0 stay undecided, and which values are decided? -/
abbrev Said := Bool × Memory
/-- What decisions with the look `U` tell. -/
def said (d : Nat) (U : Look) : Said := (U.1 == none, whole d U % (d + 2) != 0, whole d U / (d + 2) != 0)
/-- It is true. -/
theorem said_look (c : Fin (d + 1) → Vote) : ((said d (look c)).1 = true ↔ c 0 = none) ∧ ∀ v, has (said d (look c)).2 v = true ↔ ∃ p, c p = some v := by
  simp only [said, show whole d (look c) = code d c from rfl, code_digits (Nat.le_refl _), ← num_pos]
  exact ⟨by simp [look], fun | false => by simp [has, Nat.pos_iff_ne_zero] | true => by simp [has, Nat.pos_iff_ne_zero]⟩
/-- What the decisions can tell if path `P` writes them. -/
def tell (d : Nat) (P : Path) (K : List Nat) : List Said := results d (ends d P K) (said d)
/-- It lists exactly this. -/
theorem mem_tell {K : List Nat} {Q : (Fin (d + 1) → Vote) → Prop} (h : Lists K Q) (P : Path) {l : Said} : l ∈ tell d P K ↔ ∃ c, (∃ x, Q x ∧ P.run d (d + 1) x c) ∧ said d (look c) = l := by
  simp only [tell, mem_results, offers_ends h]
/-- Everything that decisions can tell. -/
def sayings : List Said := [false, true].flatMap fun q => [false, true].flatMap fun f => [false, true].map fun t => (q, f, t)
/-- Nothing is missing. -/
theorem mem_sayings : ∀ l, l ∈ sayings := by simp [sayings]

/-- Everything that a field can look like. -/
def views (d : Nat) : List Look := kinds.flatMap fun u => (codes d).map (u, ·)
/-- It lists exactly this. -/
theorem mem_views {W : Look} : W ∈ views d ↔ W.2 ∈ codes d := by obtain ⟨u, s⟩ := W; simp [views, mem_kinds]
/-- Every machine takes a pair `m` from a menu and writes `f o m.1` and `m.2`, where `o` is its input. These are all looks of the first field while the second one has a look in `Ws`.
The codes of both fields are kept in one number, and then only the bits that belong to `Ws` are looked at. -/
def both (d : Nat) (V : Look) (Ms : List (List (Vote × Vote))) (f : Vote → Vote → Vote) (Ws : List Look) : List Look :=
  let B := (d + 2) * (d + 2)
  let Xs := Ms.flatMap fun M =>
    let X := others d V M fun o m => weight d m.2 + B * weight d (f o m.1)
    M.map fun m => (f V.1 m.1, X, union Ws fun W => if W.1 = m.2 then 1 <<< W.2 else 0)
  (views d).filter fun U => Xs.any fun (u, X, Y) => U.1 == u && (X >>> (B * U.2)) &&& Y != 0
/-- It lists exactly these. -/
theorem mem_both {Ms : List (List (Vote × Vote))} {f : Vote → Vote → Vote} {Ws : List Look} (a : Fin (d + 1) → Bool) (small : ∀ W ∈ Ws, W ∈ views d) {U : Look} :
    U ∈ both d (look (full a)) Ms f Ws ↔ ∃ m : Fin (d + 1) → Vote × Vote, Offers Ms m ∧ look (fun p => f (full a p) (m p).1) = U ∧ look (fun p => (m p).2) ∈ Ws := by
  have key := mem_others (Ms := Ms) (h := fun o (m : Vote × Vote) => weight d m.2 + (d + 2) * (d + 2) * weight d (f o m.1))
    (Q := fun m₀ s => U ∈ views d ∧ U.1 = f (full a 0) m₀.1 ∧ ∃ W ∈ Ws, W.1 = m₀.2 ∧ s = (d + 2) * (d + 2) * U.2 + W.2) a
  simp only [total_pair] at key
  refine Iff.trans ?_ (key.trans (exists_congr fun m => and_congr_right fun _ => ?_))
  · simp only [both, List.mem_filter, List.any_eq_true, List.mem_flatMap, List.mem_map, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hU, _, ⟨M, hM, m₀, h₀, rfl⟩, e, h⟩
      obtain ⟨s, hX, hY⟩ := and_ne_zero.1 h
      obtain ⟨W, hW, hs⟩ := mem_union.1 hY
      split at hs
      · next same => simp [Nat.one_shiftLeft, Nat.testBit_two_pow] at hs; subst hs; exact ⟨M, hM, m₀, h₀, _, Nat.testBit_shiftRight .. ▸ hX, hU, e, W, hW, same, rfl⟩
      · simp at hs
    · rintro ⟨M, hM, m₀, h₀, _, hX, hU, e, W, hW, same, rfl⟩
      exact ⟨hU, _, ⟨M, hM, m₀, h₀, rfl⟩, e, and_ne_zero.2 ⟨W.2, Nat.testBit_shiftRight .. ▸ hX, mem_union.2 ⟨W, hW, by simp [same, Nat.one_shiftLeft]⟩⟩⟩
  · constructor
    · rintro ⟨hU, e, W, hW, same, h⟩
      obtain ⟨h1, h2⟩ := digits (codes_lt (mem_codes fun p => (m p.succ).2)) (codes_lt (mem_views.1 (small W hW))) (h.trans (Nat.add_comm _ _))
      exact ⟨Prod.ext e.symm h2, by rw [look, h1, ← same]; exact hW⟩
    · rintro ⟨rfl, hW⟩; exact ⟨mem_views.2 (mem_codes _), rfl, _, hW, rfl, Nat.add_comm _ _⟩

/-- All outcomes of a phase: how the new inputs look, and what the decisions tell. `V` is the look of the old inputs. The phase starts from a field with a code in `K`. -/
def outs (d : Nat) (V : Look) : Phase → List Nat → List (Look × Said)
  | .stem w G rest, K => outs d V rest (fills d (one d w G K))
  | .fork w G H a b, K =>
    let Ms := two d w G H K
    let T := (views d).map fun W => (W, match b with | none => [said d W] | some P => tell d P [whole d W])
    sayings.flatMap fun l =>
      let Ws := (T.filter fun e => e.2.contains l).map (·.1)
      (match a with
        | none => both d V Ms (fun o u => u.or o) Ws
        | some P => enter d V P ((both d V Ms (fun _ u => u) Ws).map (whole d))).map (·, l)
  | .apart a b, K => K.flatMap fun s =>
      let I := match a with | none => [V] | some P => enter d V P [s]
      let C := match b with | none => [(true, false, false)] | some P => tell d P [s]
      I.flatMap fun i => C.map (i, ·)
/-- **It lists exactly what the phase can do.** -/
theorem mem_outs {K : List Nat} {Q : (Fin (d + 1) → Vote) → Prop} (h : Lists K Q) (A : Phase) (a : Fin (d + 1) → Bool) {U : Look} {l : Said} :
    (U, l) ∈ outs d (look (full a)) A K ↔ ∃ x, Q x ∧ ∃ i c, A.run d (d + 1) x i c ∧ look (full (next a i)) = U ∧ said d (look c) = l := by
  induction A generalizing K Q with
  | stem w G rest ih =>
    rw [outs, ih (lists_fills h)]
    exact ⟨fun ⟨z, ⟨x, px, r⟩, i, c, s, e⟩ => ⟨x, px, i, c, ⟨z, r, s⟩, e⟩, fun ⟨x, px, i, c, ⟨z, r, s⟩, e⟩ => ⟨z, ⟨x, px, r⟩, i, c, s, e⟩⟩
  | apart a' b =>
    have I x : U ∈ (match a' with | none => [look (full a)] | some P => enter d (look (full a)) P [code d x]) ↔ ∃ i, side d (d + 1) a' x i ∧ look (full (next a i)) = U := by
      cases a' with
      | none => simp [side, full_next, eq_comm]
      | some P => simp [side, mem_enter (lists_one x)]
    have C x : l ∈ (match b with | none => [(true, false, false)] | some P => tell d P [code d x]) ↔ ∃ c, side d (d + 1) b x c ∧ said d (look c) = l := by
      cases b with
      | none =>
        have h := said_look (d := d) fun _ => none
        have : said d (look fun _ : Fin (d + 1) => none) = (true, false, false) := Prod.ext (by simpa using h.1) (Prod.ext (by simpa [has] using h.2 false) (by simpa [has] using h.2 true))
        simp [side, this, eq_comm]
      | some P => simp [side, mem_tell (lists_one x)]
    simp only [outs, List.mem_flatMap, h _, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨x, px, rfl⟩, _, hi, _, hc, rfl, rfl⟩
      obtain ⟨i, ri, ei⟩ := (I x).1 hi; obtain ⟨c, rc, ec⟩ := (C x).1 hc
      exact ⟨x, px, i, c, ⟨ri, rc⟩, ei, ec⟩
    · rintro ⟨x, px, i, c, ⟨ri, rc⟩, ei, ec⟩
      exact ⟨_, ⟨x, px, rfl⟩, _, (I x).2 ⟨i, ri, ei⟩, _, (C x).2 ⟨c, rc, ec⟩, rfl, rfl⟩
  | fork w G H a' b =>
    let Ws := (((views d).map fun W => (W, match b with | none => [said d W] | some P => tell d P [whole d W])).filter fun e => e.2.contains l).map (·.1)
    have mem W : W ∈ Ws ↔ W ∈ views d ∧ l ∈ (match b with | none => [said d W] | some P => tell d P [whole d W]) := by
      simp only [Ws, List.mem_map, List.mem_filter, List.contains_iff_mem]
      exact ⟨by rintro ⟨_, ⟨⟨W, hW, rfl⟩, hl⟩, rfl⟩; exact ⟨hW, hl⟩, fun ⟨hW, hl⟩ => ⟨_, ⟨⟨W, hW, rfl⟩, hl⟩, rfl⟩⟩
    have hW z : look z ∈ Ws ↔ ∃ c, tail d (d + 1) b z c ∧ said d (look c) = l := by
      rw [mem, and_iff_right (mem_views.2 (mem_codes _))]
      cases b with
      | none => simp [tail, eq_comm]
      | some P => simp [tail, show whole d (look z) = code d z from rfl, mem_tell (lists_one z)]
    have key f U : U ∈ both d (look (full a)) (two d w G H K) f Ws ↔
        ∃ x, Q x ∧ ∃ y z, round2 d (d + 1) w G H x y z ∧ look (fun p => f (full a p) (y p)) = U ∧ ∃ c, tail d (d + 1) b z c ∧ said d (look c) = l := by
      rw [mem_both a fun W hW => ((mem W).1 hW).1]; simp only [offers_two h, hW]
      exact ⟨fun ⟨m, ⟨x, px, r⟩, e⟩ => ⟨x, px, _, _, r, e⟩, fun ⟨x, px, y, z, r, e⟩ => ⟨fun p => (y p, z p), ⟨x, px, r⟩, e⟩⟩
    have out : (U, l) ∈ outs d (look (full a)) (.fork w G H a' b) K ↔ U ∈ match a' with
        | none => both d (look (full a)) (two d w G H K) (fun o u => u.or o) Ws
        | some P => enter d (look (full a)) P ((both d (look (full a)) (two d w G H K) (fun _ u => u) Ws).map (whole d)) := by
      simp only [outs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      exact ⟨fun ⟨_, _, _, h, e, e'⟩ => by subst e e'; exact h, fun h => ⟨l, mem_sayings l, U, h, rfl, rfl⟩⟩
    rw [out]
    cases a' with
    | none =>
      simp only [key, ← full_next]
      exact ⟨fun ⟨x, px, y, z, r, e, c, rc, ec⟩ => ⟨x, px, y, c, ⟨y, z, r, rfl, rc⟩, e, ec⟩, fun ⟨x, px, i, c, ⟨y, z, r, ri, rc⟩, e, ec⟩ => ⟨x, px, y, z, r, by cases ri; exact e, c, rc, ec⟩⟩
    | some P =>
      have L : Lists ((both d (look (full a)) (two d w G H K) (fun _ u => u) Ws).map (whole d)) fun y => ∃ x, Q x ∧ ∃ z, round2 d (d + 1) w G H x y z ∧ ∃ c, tail d (d + 1) b z c ∧ said d (look c) = l := by
        intro s; simp only [List.mem_map, key]
        constructor
        · rintro ⟨_, ⟨x, px, y, z, r, rfl, t⟩, rfl⟩; exact ⟨y, ⟨x, px, z, r, t⟩, rfl⟩
        · rintro ⟨y, ⟨x, px, z, r, t⟩, rfl⟩; exact ⟨_, ⟨x, px, y, z, r, rfl, t⟩, rfl⟩
      simp only [mem_enter L]
      exact ⟨fun ⟨i, ⟨y, ⟨x, px, z, r, c, rc, ec⟩, ri⟩, e⟩ => ⟨x, px, i, c, ⟨y, z, r, ri, rc⟩, e, ec⟩, fun ⟨x, px, i, c, ⟨y, z, r, ri, rc⟩, e, ec⟩ => ⟨i, ⟨y, ⟨x, px, z, r, c, rc, ec⟩, ri⟩, e⟩⟩

/-! ### Places -/

/-- The phase at place `j` of the list. The place after the last one is idle. It is for an empty `loop`. -/
def phaseAt (start loop : List Phase) (j : Nat) : Phase := (start ++ loop).getD j idle
/-- The place that comes after place `j`. -/
def after (start loop : List Phase) (j : Nat) : Nat := if j + 1 < (start ++ loop).length then j + 1 else start.length
/-- The place of phase `t`. -/
def place (start loop : List Phase) : Nat → Nat
  | 0 => 0
  | t + 1 => after start loop (place start loop t)
/-- No place is outside the list, apart from the idle one. -/
theorem place_le : ∀ t, place start loop t ≤ (start ++ loop).length
  | 0 => Nat.zero_le _
  | t + 1 => by rw [place, after]; split <;> simp at * <;> omega
/-- The places run through `start` and then round and round in `loop`. -/
theorem place_eq (t : Nat) : place start loop t = if t < start.length then t else if loop.length = 0 then start.length else start.length + (t - start.length) % loop.length := by
  induction t with
  | zero => rcases Nat.eq_zero_or_pos start.length with h | h <;> simp [place, h]
  | succ t ih =>
    rw [place, ih, after, List.length_append]
    rcases Nat.lt_or_ge t start.length with h | h
    · by_cases h' : t + 1 < start.length
      · simp [h, h']; omega
      · simp [h, show t + 1 = start.length by omega]
    · have h' : ¬ t + 1 < start.length := by omega
      by_cases l : loop.length = 0
      · simp [l, Nat.not_lt.2 h, h']
      · have := Nat.mod_lt (t - start.length) (Nat.pos_of_ne_zero l)
        have next : (t + 1 - start.length) % loop.length = if (t - start.length) % loop.length + 1 < loop.length then (t - start.length) % loop.length + 1 else 0 := by
          rw [show t + 1 - start.length = t - start.length + 1 by omega, ← Nat.mod_add_mod]; split
          · rw [Nat.mod_eq_of_lt (by omega)]
          · rw [show (t - start.length) % loop.length + 1 = loop.length by omega, Nat.mod_self]
        simp only [Nat.not_lt.2 h, h', l, if_false, next]
        split <;> split <;> omega
/-- So the phase at the place of phase `t` is phase `t`. -/
theorem phaseAt_place (t : Nat) : phaseAt start loop (place start loop t) = forever start loop t := by
  rw [place_eq, phaseAt, forever]; split
  · simp [List.getD, List.getElem?_append_left, *]
  · split
    · have : loop = [] := List.length_eq_zero_iff.1 ‹_›; simp [this]
    · simp [List.getD, List.getElem?_append_right]

/-! ### The rules of the language -/

instance (b : Bool) (w : Net) (G : Guard) : Decidable (G.fits d b w) :=
  inferInstanceAs (Decidable (G.need < d ∧ (G.need = 0 → G.pred = .any) ∧ (G.pred = .min ∨ G.pred = .most → b = true) ∧ ∀ c ∈ w.hear, c < d ∧ (G.need = 0 ∨ G.need = c)))
instance (G H : Guard) : Decidable (G.le H) := inferInstanceAs (Decidable (_ ∧ _))
instance decPath : ∀ b (P : Path), Decidable (P.fits d b)
  | b, .last w G => inferInstanceAs (Decidable (G.fits d b w))
  | _, .more _ _ rest => have := decPath false rest; inferInstanceAs (Decidable (_ ∧ _))
instance decPhase : ∀ b (A : Phase), Decidable (A.fits d b)
  | _, .stem _ _ rest => have := decPhase false rest; inferInstanceAs (Decidable (_ ∧ _))
  | b, .fork w G H i c => inferInstanceAs (Decidable (G.fits d b w ∧ H.fits d b w ∧ (∀ P ∈ i, P.fits d false) ∧ ∀ P ∈ c, P.fits d false))
  | b, .apart i c => inferInstanceAs (Decidable ((∀ P ∈ i, P.fits d b) ∧ ∀ P ∈ c, P.fits d b))

/-- Do the phases in the list keep to the rules? -/
def legal (d : Nat) (L : List Phase) : Bool :=
  let Gs := L.flatMap Phase.guards
  (∀ A ∈ L, A.fits d true) ∧ ∀ G ∈ Gs, ∀ H ∈ Gs, G.le H ∨ H.le G
/-- Every phase that is run is in the list or idle. -/
theorem forever_mem (t : Nat) : forever start loop t ∈ start ++ loop ∨ forever start loop t = idle := by
  rw [← phaseAt_place, phaseAt, List.getD]
  cases h : (start ++ loop)[place start loop t]? with
  | none => exact .inr rfl
  | some A => exact .inl (List.mem_of_getElem? h)
/-- Every phase in the list is run. -/
theorem mem_forever {A : Phase} (h : A ∈ start ++ loop) : ∃ t, forever start loop t = A := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  rw [List.length_append] at hj
  have : place start loop j = j := by
    rw [place_eq]; split
    · rfl
    · rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨j, by rw [← phaseAt_place, this, phaseAt]; simp [List.getD, hj]⟩
/-- So it is enough to look at the list. -/
theorem legal_iff : legal d (start ++ loop) = true ↔ Legal d (forever start loop) := by
  simp only [legal, decide_eq_true_eq, List.mem_flatMap]
  constructor
  · refine fun ⟨f, g⟩ => ⟨fun t => ?_, fun s t G H hG hH => ?_⟩
    · rcases forever_mem t with h | h
      · exact f _ h
      · rw [h]; exact ⟨nofun, nofun⟩
    · have mem {t G} (h : G ∈ (forever start loop t).guards) : ∃ A ∈ start ++ loop, G ∈ A.guards := by
        rcases forever_mem t with h' | h'
        · exact ⟨_, h', h⟩
        · rw [h'] at h; cases h
      exact g G (mem hG) H (mem hH)
  · refine fun ⟨f, g⟩ => ⟨fun A hA => ?_, fun G ⟨A, hA, hG⟩ H ⟨B, hB, hH⟩ => ?_⟩
    · obtain ⟨t, rfl⟩ := mem_forever hA; exact f t
    · obtain ⟨s, rfl⟩ := mem_forever hA; obtain ⟨t, rfl⟩ := mem_forever hB; exact g s t G H hG hH

/-! ### The graph of all runs -/

/-- Everything that inputs can look like. -/
def inputs (d : Nat) : List Look := [false, true].flatMap fun o => (List.range (d + 1)).map fun t => (some o, d - t + (d + 2) * t)
/-- It lists exactly this. -/
theorem mem_inputs {V : Look} : V ∈ inputs d ↔ ∃ a : Fin (d + 1) → Bool, look (full a) = V := by
  have key (a : Fin d → Bool) : code d (full a) = d - count a + (d + 2) * count a := by
    have ones : num (full a) (some true) = count a := count_congr fun p => by cases h : a p <;> simp [full, h]
    have none : num (full a) none = 0 := num_zero.2 (by simp [full])
    have := num_sum (full a); rw [code_eq, ones]; omega
  simp only [inputs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨o, -, t, ht, rfl⟩
    obtain ⟨a, -, c⟩ := exists_sub (fun _ : Fin d => true) t (by rw [count_true]; omega)
    exact ⟨Fin.cases (motive := fun _ => Bool) o a, by rw [← c]; exact congrArg (Prod.mk _) (key a)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a 0, by simp, _, Nat.lt_succ_of_le (count_le _), congrArg (Prod.mk _) (key fun p => a p.succ).symm⟩

/-- Place, inputs and memory as one number. -/
def node (d j : Nat) (V : Look) (m : Memory) : Nat := V.2 + (d + 2) * (d + 2) * ((V.1 == some true).toNat + 2 * (m.1.toNat + 2 * (m.2.toNat + 2 * j)))
/-- They can be read off from it. -/
theorem node_inj {j j' : Nat} {V V' : Look} {m m' : Memory} (hV : V ∈ inputs d) (hV' : V' ∈ inputs d) (e : node d j V m = node d j' V' m') : j = j' ∧ V = V' ∧ m = m' := by
  obtain ⟨a, rfl⟩ := mem_inputs.1 hV; obtain ⟨a', rfl⟩ := mem_inputs.1 hV'
  have same : ∀ u v : Bool, u.toNat = v.toNat → u = v := by decide
  obtain ⟨e1, e⟩ := digits (codes_lt (mem_codes _)) (codes_lt (mem_codes _)) e
  obtain ⟨e2, e⟩ := digits (Bool.toNat_lt _) (Bool.toNat_lt _) e
  obtain ⟨e3, e⟩ := digits (Bool.toNat_lt _) (Bool.toNat_lt _) e
  obtain ⟨e4, e⟩ := digits (Bool.toNat_lt _) (Bool.toNat_lt _) e
  exact ⟨e, Prod.ext (by simpa [look, full] using same _ _ e2) e1, Prod.ext (same _ _ e3) (same _ _ e4)⟩

/-- Everything that can happen: every place, everything that the inputs can look like, and all outcomes of the phase. -/
def table (d : Nat) (start loop : List Phase) : List (Nat × Look × List (Look × Said)) :=
  (List.range ((start ++ loop).length + 1)).flatMap fun j => (inputs d).map fun V => (j, V, outs d V (phaseAt start loop j) [whole d V])
/-- All nodes, each with its followers. `Ms` lists the memories that matter. `follow m l` is the memory after a phase whose decisions tell `l`, or nothing if such a phase does not count. -/
def graph (d : Nat) (start loop : List Phase) (T : List (Nat × Look × List (Look × Said))) (Ms : List Memory) (follow : Memory → Said → Option Memory) : List (Nat × List Nat) :=
  T.flatMap fun (j, V, O) => Ms.map fun m => (node d j V m, O.filterMap fun (U, l) => (follow m l).map (node d (after start loop j) U))

/-- The node of phase `t` with inputs `a` and memory `m`, and its followers. -/
def spot (d : Nat) (start loop : List Phase) (follow : Memory → Said → Option Memory) (t : Nat) (a : Fin (d + 1) → Bool) (m : Memory) : Nat × List Nat :=
  (node d (place start loop t) (look (full a)) m,
    (outs d (look (full a)) (forever start loop t) [code d (full a)]).filterMap fun (U, l) => (follow m l).map (node d (place start loop (t + 1)) U))
/-- The followers are what one phase can do. -/
theorem mem_spot {follow : Memory → Said → Option Memory} {a : Fin (d + 1) → Bool} {m : Memory} {s : Nat} : s ∈ (spot d start loop follow t a m).2 ↔
    ∃ i c, (forever start loop t).run d (d + 1) (full a) i c ∧ ∃ m', follow m (said d (look c)) = some m' ∧ node d (place start loop (t + 1)) (look (full (next a i))) m' = s := by
  constructor
  · intro h
    obtain ⟨⟨U, l⟩, o, h⟩ := List.mem_filterMap.1 h
    obtain ⟨m', f, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨_, rfl, i, c, r, rfl, rfl⟩ := (mem_outs (lists_one _) _ a).1 o
    exact ⟨i, c, r, m', f, e⟩
  · rintro ⟨i, c, r, m', h, e⟩
    exact List.mem_filterMap.2 ⟨(_, _), (mem_outs (lists_one _) _ a).2 ⟨_, rfl, i, c, r, rfl, rfl⟩, Option.map_eq_some_iff.2 ⟨m', h, e⟩⟩
/-- It is in the graph. -/
theorem spot_mem {follow : Memory → Said → Option Memory} {Ms : List Memory} {a : Fin (d + 1) → Bool} {m : Memory} (h : m ∈ Ms) :
    spot d start loop follow t a m ∈ graph d start loop (table d start loop) Ms follow := by
  simp only [graph, table, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨_, ⟨_, Nat.lt_succ_of_le (place_le t), _, mem_inputs.2 ⟨a, rfl⟩, rfl⟩, m, h, by rw [phaseAt_place]; rfl⟩

/-! ### Removing nodes until nothing changes -/

/-- The set of the nodes in a list. -/
def nodes (X : List (Nat × List Nat)) : Nat := union X fun e => 1 <<< e.1
/-- Its members. -/
theorem mem_nodes {X : List (Nat × List Nat)} {s : Nat} : (nodes X).testBit s = true ↔ ∃ e ∈ X, e.1 = s := by
  simp [nodes, mem_union, Nat.one_shiftLeft, Nat.testBit_two_pow]
/-- Removes the nodes that may not stay, again and again, at most `k` times. `keep m S` says whether a node with followers `S` may stay if `m` is the set of the nodes that are left. -/
def shrink (keep : Nat → List Nat → Bool) : Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, X => X
  | k + 1, X =>
    let m := nodes X
    if X.all fun e => keep m e.2 then X else shrink keep k (X.filter fun e => keep m e.2)
/-- What is left in the end. -/
def core (keep : Nat → List Nat → Bool) (X : List (Nat × List Nat)) : List (Nat × List Nat) := shrink keep X.length X
/-- Nothing is added. -/
theorem core_sub {keep : Nat → List Nat → Bool} {e : Nat × List Nat} {X : List (Nat × List Nat)} : e ∈ core keep X → e ∈ X := by
  suffices ∀ k X, e ∈ shrink keep k X → e ∈ X from this _ X
  intro k; induction k with
  | zero => exact fun _ => id
  | succ k ih =>
    intro X h; rw [shrink] at h; split at h
    · exact h
    · exact (List.mem_filter.1 (ih _ h)).1
/-- Every node that is left may stay. -/
theorem core_stable {keep : Nat → List Nat → Bool} {e : Nat × List Nat} {X : List (Nat × List Nat)} : e ∈ core keep X → keep (nodes (core keep X)) e.2 = true := by
  suffices ∀ k X, X.length ≤ k → e ∈ shrink keep k X → keep (nodes (shrink keep k X)) e.2 = true from this _ X (Nat.le_refl _)
  intro k; induction k with
  | zero => intro X hk h; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hk)] at h; cases h
  | succ k ih =>
    intro X hk h; rw [shrink] at h ⊢; split at h
    · next all => rw [if_pos all]; exact List.all_eq_true.1 all e h
    · next all =>
      rw [if_neg all]; refine ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ hk)) h
      rw [List.length_filter_lt_length_iff_exists]; simpa using all
/-- Nodes that may stay as long as all of their kind are there are never removed. -/
theorem core_keeps {keep : Nat → List Nat → Bool} {P : Nat × List Nat → Prop} {X : List (Nat × List Nat)} (hX : ∀ e, P e → e ∈ X) (h : ∀ Y, (∀ e, P e → e ∈ Y) → ∀ e, P e → keep (nodes Y) e.2 = true) :
    ∀ e, P e → e ∈ core keep X := by
  suffices ∀ k Y, (∀ e, P e → e ∈ Y) → ∀ e, P e → e ∈ shrink keep k Y from this _ X hX
  intro k; induction k with
  | zero => exact fun _ => id
  | succ k ih =>
    intro Y hY; rw [shrink]; split
    · exact hY
    · exact ih _ fun e he => List.mem_filter.2 ⟨hY e he, h Y hY e he⟩
/-- If the node of a spot is left, the spot is left: no other entry of the graph has the same node. -/
theorem spot_left {follow : Memory → Said → Option Memory} {Ms : List Memory} {keep : Nat → List Nat → Bool} {a : Fin (d + 1) → Bool} {m : Memory}
    (h : (nodes (core keep (graph d start loop (table d start loop) Ms follow))).testBit (node d (place start loop t) (look (full a)) m) = true) :
    spot d start loop follow t a m ∈ core keep (graph d start loop (table d start loop) Ms follow) ∧ m ∈ Ms := by
  obtain ⟨e, he, same⟩ := mem_nodes.1 h
  have := core_sub he
  simp only [graph, table, List.mem_flatMap, List.mem_map] at this
  obtain ⟨_, ⟨j, -, V, hV, rfl⟩, m', hm, rfl⟩ := this
  obtain ⟨rfl, rfl, rfl⟩ := node_inj hV (mem_inputs.2 ⟨a, rfl⟩) same
  rw [phaseAt_place] at he; exact ⟨he, hm⟩

/-! ### Waiting for ever -/

/-- Only phases in which machine 0 stays undecided count. Nothing is remembered. -/
def wait (m : Memory) (l : Said) : Option Memory := if l.1 then some m else none
/-- Can machine 0 stay undecided for ever? Nodes without a follower are removed until none is left. -/
def hangs (d : Nat) (start loop : List Phase) (T : List (Nat × Look × List (Look × Said))) : Bool :=
  let m := nodes (core (fun m S => S.any m.testBit) (graph d start loop T [(false, false)] wait))
  (inputs d).any fun V => m.testBit (node d 0 V (false, false))
/-- The answer is right. -/
theorem hangs_iff : hangs d start loop (table d start loop) = true ↔ ∃ r : Run d (d + 1) (forever start loop), ∀ t, r.decide t 0 = none := by
  simp only [hangs, List.any_eq_true]
  constructor
  · rintro ⟨_, hV, h⟩
    obtain ⟨a, rfl⟩ := mem_inputs.1 hV
    let X := core (fun m S => S.any m.testBit) (graph d start loop (table d start loop) [(false, false)] wait)
    obtain ⟨r, -, h⟩ := Run.build (I := fun t b => spot d start loop wait t b (false, false) ∈ X) (D := fun _ c => c 0 = none) (spot_left (t := 0) h).1 fun t b hb => by
      obtain ⟨s, hs, bit⟩ := List.any_eq_true.1 (core_stable hb)
      obtain ⟨i, c, r, m', e, rfl⟩ := mem_spot.1 hs
      rw [wait] at e; split at e <;> cases e
      exact ⟨i, c, r, (spot_left bit).1, (said_look c).1.1 ‹_›⟩
    exact ⟨r, h⟩
  · rintro ⟨r, hr⟩
    refine ⟨_, mem_inputs.2 ⟨r.input 0, rfl⟩, mem_nodes.2 ⟨spot d start loop wait 0 (r.input 0) (false, false), core_keeps (P := fun e => ∃ t, e = spot d start loop wait t (r.input t) (false, false)) ?_ ?_ _ ⟨0, rfl⟩, rfl⟩⟩
    · rintro _ ⟨t, rfl⟩; exact spot_mem (by simp)
    · rintro Y hY _ ⟨t, rfl⟩
      obtain ⟨i, h, e⟩ := r.step t
      have e : r.input (t + 1) = next (r.input t) i := funext e
      exact List.any_eq_true.2 ⟨_, mem_spot.2 ⟨i, _, h, (false, false), if_pos ((said_look _).1.2 (hr t)), rfl⟩, mem_nodes.2 ⟨_, hY _ ⟨t + 1, rfl⟩, by rw [e]; rfl⟩⟩

/-! ### Two different decisions -/

/-- Every phase counts, and what is decided in it is remembered. -/
def recall (m : Memory) (l : Said) : Option Memory := some (m.1 || l.2.1, m.2 || l.2.2)
/-- A value was decided if it was decided before or is decided now. -/
theorem has_recall {m : Memory} {l : Said} : ∀ v, has (m.1 || l.2.1, m.2 || l.2.2) v = (has m v || has l.2 v) | false | true => rfl
/-- The memories in which not yet both values were decided. -/
def memories : List Memory := [(false, false), (true, false), (false, true)]
/-- It lists exactly these. -/
theorem mem_memories : ∀ {m : Memory}, m ∈ memories ↔ ¬ ∀ v, has m v = true := by
  rintro ⟨_ | _, _ | _⟩ <;> simp [memories, has]
/-- Can two decisions differ? Nodes with a follower that is not in the list are removed until none is left. At first these are the nodes from which both values can be decided with the next phase. -/
def clashes (d : Nat) (start loop : List Phase) (T : List (Nat × Look × List (Look × Said))) : Bool :=
  let m := nodes (core (fun m S => S.all m.testBit) (graph d start loop T memories recall))
  (inputs d).any fun V => !m.testBit (node d 0 V (false, false))

/-- A run can start with any one phase. -/
theorem prepend {A B : Nat → Phase} (e : ∀ t, A (t + 1) = B t) {a : Fin n → Bool} {i c : Fin n → Vote} (h : (A 0).run d n (full a) i c) (r : Run d n B) (hr : r.input 0 = next a i) :
    ∃ r' : Run d n A, r'.input 0 = a ∧ r'.decide 0 = c ∧ ∀ t, r'.decide (t + 1) = r.decide t :=
  ⟨⟨fun | 0 => a | t + 1 => r.input t, fun | 0 => c | t + 1 => r.decide t, fun | 0 => ⟨i, h, fun p => by simp [hr, next]⟩ | t + 1 => e t ▸ r.step t⟩, rfl, rfl, fun _ => rfl⟩
/-- From the inputs `a` at phase `t`, every value that is not in the memory `m` can still be decided. -/
def Open (d : Nat) (start loop : List Phase) (t : Nat) (a : Fin (d + 1) → Bool) (m : Memory) : Prop :=
  ∃ r : Run d (d + 1) fun s => forever start loop (s + t), r.input 0 = a ∧ ∀ v, has m v = true ∨ ∃ s p, r.decide s p = some v
/-- The answer is right. -/
theorem clashes_iff (legal : Legal d (forever start loop)) : clashes d start loop (table d start loop) = true ↔ Disagrees d (d + 1) (forever start loop) := by
  simp only [clashes, List.any_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨_, hV, h⟩
    obtain ⟨a, rfl⟩ := mem_inputs.1 hV
    by_cases b : Open d start loop 0 a (false, false)
    · obtain ⟨r, -, h⟩ := b
      obtain ⟨t, p, h0⟩ := (h false).resolve_left nofun; obtain ⟨s, q, h1⟩ := (h true).resolve_left nofun
      exact ⟨r, t, p, s, q, h0, h1⟩
    · refine absurd (h.symm.trans (mem_nodes.2 ⟨spot d start loop recall 0 a (false, false), ?_, rfl⟩)) nofun
      refine core_keeps (P := fun e => ∃ t a m, e = spot d start loop recall t a m ∧ ¬ Open d start loop t a m) ?_ ?_ _ ⟨0, a, _, rfl, b⟩
      · rintro _ ⟨t, a, m, rfl, b⟩
        obtain ⟨r, hr, -⟩ := Run.total (A := fun s => forever start loop (s + t)) (fun _ => legal.1 _) d.succ_pos a
        exact spot_mem (mem_memories.2 fun h => b ⟨r, hr, fun v => .inl (h v)⟩)
      · rintro Y hY _ ⟨t, a, m, rfl, b⟩
        refine List.all_eq_true.2 fun s hs => ?_
        obtain ⟨i, c, h, _, e, rfl⟩ := mem_spot.1 hs; cases e
        refine mem_nodes.2 ⟨spot d start loop recall (t + 1) (next a i) _, hY _ ⟨t + 1, next a i, _, rfl, fun ⟨r, hr, g⟩ => b ?_⟩, rfl⟩
        obtain ⟨r', hr', now, later⟩ := prepend (A := fun s => forever start loop (s + t)) (fun s => congrArg _ (by omega)) (by simpa using h) r hr
        refine ⟨r', hr', fun v => (g v).elim (fun g => ?_) fun ⟨s, p, g⟩ => .inr ⟨s + 1, p, later s ▸ g⟩⟩
        rw [has_recall, Bool.or_eq_true] at g
        exact g.imp id fun g => have ⟨p, hp⟩ := ((said_look c).2 v).1 g; ⟨0, p, now ▸ hp⟩
  · rintro ⟨r, t, p, s, q, h0, h1⟩
    refine Classical.byContradiction fun no => ?_
    have inv k : ∃ m, spot d start loop recall k (r.input k) m ∈ core (fun m S => S.all m.testBit) (graph d start loop (table d start loop) memories recall) ∧ ∀ v t p, t < k → r.decide t p = some v → has m v = true := by
      induction k with
      | zero => exact ⟨_, (spot_left (t := 0) (Bool.not_eq_false _ |>.mp fun h => no ⟨_, mem_inputs.2 ⟨r.input 0, rfl⟩, h⟩)).1, nofun⟩
      | succ k ih =>
        obtain ⟨m, hm, old⟩ := ih
        obtain ⟨i, h, e⟩ := r.step k
        have bit := List.all_eq_true.1 (core_stable hm) _ (mem_spot.2 ⟨i, _, h, _, rfl, rfl⟩)
        rw [← show r.input (k + 1) = next (r.input k) i from funext e] at bit
        refine ⟨_, (spot_left bit).1, fun v t p ht hv => ?_⟩
        rw [has_recall, Bool.or_eq_true]
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | rfl
        · exact .inl (old v t p h hv)
        · exact .inr (((said_look _).2 v).2 ⟨p, hv⟩)
    obtain ⟨m, hm, all⟩ := inv (t + s + 1)
    exact mem_memories.1 (spot_left (mem_nodes.2 ⟨_, hm, rfl⟩)).2 fun | false => all _ t p (by omega) h0 | true => all _ s q (by omega) h1

end Checker

/-! ### The answer -/
open Checker

/-- Does this algorithm solve consensus with every number of machines? `start` is run once and then `loop` for ever. All shares are written over `d`. Looks only at `d + 1` machines. -/
def settles (d : Nat) (start loop : List Phase) : Bool :=
  decide (0 < d) && legal d (start ++ loop) && let T := table d start loop; !clashes d start loop T && !hangs d start loop T
/-- **The answer is exact.** It is yes if and only if the algorithm keeps to the rules and works with `d + 1` machines. -/
theorem settles_iff : settles d start loop = true ↔ 0 < d ∧ Legal d (forever start loop) ∧ Solves d (d + 1) (forever start loop) := by
  simp only [settles, Bool.and_eq_true, decide_eq_true_eq, legal_iff, Bool.not_eq_true', and_assoc]
  refine and_congr_right fun _ => and_congr_right fun legal => and_congr ?_ ?_
  · rw [← Bool.not_eq_true, clashes_iff legal]
  · rw [← Bool.not_eq_true, hangs_iff]; exact not_congr ⟨fun ⟨r, h⟩ => ⟨r, 0, h⟩, Hangs.zero⟩
/-- **If the answer is yes, the algorithm solves consensus with every number of machines.** -/
theorem settles_sound (h : settles d start loop = true) : ∀ n, 0 < n → Solves d n (forever start loop) :=
  have ⟨hd, legal, h⟩ := settles_iff.1 h; cutoff hd legal h
end Machines
