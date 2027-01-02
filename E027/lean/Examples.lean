import Count
import Rules
/-!
Two voting algorithms for every `d ≥ 2`. Model.lean defines the language. Lean 4.24.0, no Mathlib.

* `strict` solves consensus with up to `d` machines. With any larger number, both agreement and termination can fail.
  So a check with up to `d` machines says nothing about larger numbers.
* `cycle` makes everybody decide within three phases with up to `2d` machines. With any larger number it can run for ever without one decision.
  So a check of termination on its own needs at least `2d+1` machines.

In both, `d` is the least common denominator of the shares, as in the paper.
-/
namespace Machines
variable {d n k : Nat} {a S : Fin n → Bool} {x i c : Fin n → Vote} {y : Vote}

/-! ### What the guards do

`S` is the set of machines that are heard. `fun q => some (a q)` is a field without blanks, such as the inputs. -/

/-- Whoever hears no value writes nothing. -/
theorem nothing_gives (G : Guard) (h : ∀ q, S q = true → x q = none) : G.gives d n (heard x S) none := by
  have h (v) : heard x S v = 0 := Nat.eq_zero_of_not_pos fun h' => by
    obtain ⟨q, hq, e⟩ := heard_pos.mp h'; simp [h q hq] at e
  simp [Guard.gives, Guard.allows, h]

/-- `any` with share 0 takes some value that was heard, and writes nothing only if no value was heard. -/
theorem any_gives (hd : 0 < d) : (Guard.mk 0 .any).gives d n (heard x S) y ↔
    (∀ v, y = some v → ∃ q, S q = true ∧ x q = some v) ∧ (y = none → ∀ q, S q = true → x q = none) := by
  have h (v) : (Guard.mk 0 .any).allows d n (heard x S) v ↔ ∃ q, S q = true ∧ x q = some v := by
    rw [← heard_pos]
    have : 0 < heard x S v → 0 < heard x S false + heard x S true := by cases v <;> omega
    simpa [Guard.allows, Guard.need, hd] using this
  cases y <;> simp only [Guard.gives, h, Option.eq_none_iff_forall_ne_some] <;> grind

/-- `any` on a field without blanks can take the value of any heard machine, if enough machines were heard. -/
theorem any_takes (h : k * n < d * count S) (q : Fin n) (hq : S q = true) :
    (Guard.mk k .any).gives d n (heard (fun q => some (a q)) S) (some (a q)) := by
  refine ⟨?_, heard_pos.mpr ⟨q, hq, rfl⟩⟩
  rw [heard_add]; exact h

/-- `min` on a field without blanks takes 1 if only ones were heard and 0 otherwise, if enough machines were heard. -/
theorem min_gives (h : k * n < d * count S) :
    (Guard.mk k .min).gives d n (heard (fun q => some (a q)) S) y ↔ y = some (decide (∀ q, S q = true → a q = true)) := by
  have h0 := heard_pos (x := fun q => some (a q)) (S := S) (v := false)
  rw [← heard_add a S] at h
  cases y <;> simp [Guard.gives, Guard.allows, Guard.need, h] <;> grind

/-- `all` on a field without blanks takes `v` exactly when only `v` was heard, if enough machines were heard. -/
theorem all_gives (h : k * n < d * count S) :
    (Guard.mk k .all).gives d n (heard (fun q => some (a q)) S) y ↔ ∀ v, (y = some v ↔ ∀ q, S q = true → a q = v) := by
  have h0 (v) := heard_pos (x := fun q => some (a q)) (S := S) (v := v)
  have h1 := exists_of_share h
  rw [← heard_add a S] at h
  cases y <;> simp [Guard.gives, Guard.allows, Guard.need, h] <;> grind

/-- What the network promises with `⟨some k, false⟩`: everybody hears more than `k/d` of all machines. -/
theorem ok_hear {S : Fin n → Fin n → Bool} : Net.ok d n ⟨some k, false⟩ S ↔ ∀ p, k * n < d * count (S p) := by simp [Net.ok]

/-! ### Rounds in which messages get lost -/

/-- What one round does to two fields from the same messages, two rounds can do as well. -/
theorem round2_apart {w : Net} {G H : Guard} {y z : Fin n → Vote} (h : round2 d n w G H x y z) : round d n w G x y ∧ round d n w H x z :=
  have ⟨S, ok, h⟩ := h
  ⟨⟨S, ok, fun p => (h p).1⟩, S, ok, fun p => (h p).2⟩

/-- Without the first `m` machines, more than `(d-1)/d` of all machines are left if `d * m < n`. -/
theorem enough (hd : 0 < d) (m : Nat) (h : d * m < n) : (d - 1) * n < d * (n - m) := by
  have := Nat.le_mul_of_pos_left n hd
  rw [Nat.mul_sub, Nat.sub_one_mul]; omega

/-- Each machine `p` may miss the first `m p` machines, as long as enough are left. -/
theorem miss (m : Fin n → Nat) (h : ∀ p, k * n < d * (n - m p)) : Net.ok d n ⟨some k, false⟩ fun p q => decide (m p ≤ q.val) := by
  simpa [ok_hear, count_from] using h

/-- Only machine 0 has input 0, and one message may get lost. Then any set `M` of machines can miss the 0 and hear only ones. The others take 0 and see both values. -/
theorem split_round (h : k * n < d * (n - 1)) (M : Fin n → Bool) :
    round2 d n ⟨some k, false⟩ ⟨k, .min⟩ ⟨k, .all⟩ (fun q => some (decide (1 ≤ q.val))) (fun p => some (M p)) fun p => if M p then some true else none := by
  have hn : 1 < n := by apply Classical.byContradiction; intro hn; simp [show n - 1 = 0 by omega] at h
  have zero : ∃ q : Fin n, q.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have one : ∃ q : Fin n, q.val = 1 := ⟨⟨1, hn⟩, rfl⟩
  have ok := miss (k := k) (fun p => if M p then 1 else 0) fun p => Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left d (by dsimp only; split <;> omega))
  refine ⟨_, ok, fun p => ?_⟩
  rw [min_gives (ok_hear.mp ok p), all_gives (ok_hear.mp ok p)]
  cases hp : M p <;> simp [hp] <;> grind

/-- All but the first `m` machines have input 0, and `m` messages may get lost. Then everybody can hear only zeros. -/
theorem zero_round (m : Nat) (h : k * n < d * (n - m)) (ha : ∀ q, m ≤ q.val → a q = false) :
    round2 d n ⟨some k, false⟩ ⟨k, .min⟩ ⟨k, .all⟩ (fun q => some (a q)) (fun _ => some false) fun _ => some false := by
  have hn : m < n := by apply Classical.byContradiction; intro hn; simp [show n - m = 0 by omega] at h
  have zero : ∃ q : Fin n, m ≤ q.val ∧ a q = false := ⟨⟨m, hn⟩, Nat.le_refl m, ha _ (Nat.le_refl m)⟩
  have ok := miss (fun _ : Fin n => m) fun _ => h
  refine ⟨_, ok, fun p => ?_⟩
  rw [min_gives (ok_hear.mp ok p), all_gives (ok_hear.mp ok p)]
  simpa [zero] using ha

/-- Only the first two machines hold something, and there are more than `2d` machines. Then everybody can miss both and hear nothing. -/
theorem blank_round (hd : 0 < d) (hn : 2 * d < n) (G : Guard) (hx : ∀ q, 2 ≤ q.val → x q = none) : round d n ⟨some (d - 1), false⟩ G x fun _ => none :=
  ⟨_, miss (fun _ => 2) fun _ => enough hd 2 (by omega), fun _ => nothing_gives G (by simpa using hx)⟩

/-! ### First example -/

/-- Two phases of one round each, in turn. In both, everybody hears more than `(d-1)/d` of all machines. The first decides if only one value was heard. The second takes the smallest value heard as new input. -/
def strict (d t : Nat) : Phase :=
  if t % 2 = 0 then .apart none (some (.last ⟨some (d - 1), false⟩ ⟨d - 1, .all⟩)) else .apart (some (.last ⟨some (d - 1), false⟩ ⟨d - 1, .min⟩)) none

/-- It follows the rules of the language. -/
theorem strict_legal (hd : 2 ≤ d) : Legal d (strict d) := by
  have all_guards : ∀ t G, G ∈ (strict d t).guards → G = ⟨d - 1, .all⟩ ∨ G = ⟨d - 1, .min⟩ := by
    intro t G; unfold strict; split <;> simp [Phase.guards, Path.guards] <;> grind
  refine ⟨fun t => by unfold strict; split <;> simp [Phase.fits, Path.fits, Guard.fits, Guard.need] <;> omega, fun s t G H hG hH => ?_⟩
  rcases all_guards s G hG with rfl | rfl <;> rcases all_guards t H hH with rfl | rfl <;> simp [Guard.le, Guard.need]

/-- With at most `d` machines everybody hears everybody. So in the first phase a machine decides `v` exactly when all inputs are `v`, and in the second all take the same input. -/
theorem strict_small (hn : n ≤ d) (r : Run d n (strict d)) (t : Nat) (p : Fin n) :
    (t % 2 = 0 → r.input (t + 1) p = r.input t p ∧ ∀ v, (r.decide t p = some v ↔ ∀ q, r.input t q = v)) ∧
    (t % 2 = 1 → r.input (t + 1) p = decide (∀ q, r.input t q = true) ∧ r.decide t p = none) := by
  obtain ⟨_, h, new⟩ := r.step t
  constructor <;> intro ht
  · rw [strict, if_pos ht] at h
    obtain ⟨rfl, S, ok, h⟩ := h
    have ok := ok_hear.mp ok p
    have h := (all_gives ok).mp (h p)
    simp only [all_of_most hn ok, true_implies] at h
    exact ⟨by simp [new], h⟩
  · rw [strict, if_neg (by omega)] at h
    obtain ⟨⟨S, ok, h⟩, e⟩ := h
    have ok := ok_hear.mp ok p
    have h := (min_gives ok).mp (h p)
    simp only [all_of_most hn ok, true_implies] at h
    exact ⟨by simp [new, h], by rw [e]⟩

/-- With at most `d` machines it solves consensus: after two phases all inputs are equal, and equal inputs stay and are decided. -/
theorem strict_solves (hn : n ≤ d) : Solves d n (strict d) := by
  have half (t : Nat) : t % 2 = 0 ∨ t % 2 = 1 := by omega
  constructor
  · rintro ⟨r, t, p, s, q, h0, h1⟩
    have all (t p v) (h : r.decide t p = some v) : ∀ q, r.input t q = v := by
      rcases half t with e | e
      · exact (((strict_small hn r t p).1 e).2 v).mp h
      · simp [((strict_small hn r t p).2 e).2] at h
    have keep (v t k) (h : ∀ q, r.input t q = v) : ∀ q, r.input (t + k) q = v := by
      induction k with
      | zero => exact h
      | succ k ih =>
        intro q; have : Nonempty (Fin n) := ⟨q⟩
        rw [← Nat.add_assoc]
        rcases half (t + k) with e | e
        · rw [((strict_small hn r (t + k) q).1 e).1, ih]
        · rw [((strict_small hn r (t + k) q).2 e).1]; cases v <;> simp [ih]
    have e0 := keep _ t s (all t p _ h0) p
    have e1 := keep _ s t (all s q _ h1) p
    rw [Nat.add_comm, e0] at e1; contradiction
  · rintro ⟨r, p, h⟩
    have := (((strict_small hn r 2 p).1 rfl).2 _).mpr fun q => ((strict_small hn r 1 q).2 rfl).1
    simp [h] at this

/-- An even phase is one round that only decides. -/
theorem strict_decides {t : Nat} (ht : t % 2 = 0) (h : round d n ⟨some (d - 1), false⟩ ⟨d - 1, .all⟩ x c) : (strict d t).run d n x (fun _ => none) c := by
  rw [strict, if_pos ht]; exact ⟨rfl, h⟩
/-- An odd phase is one round that only writes inputs. -/
theorem strict_takes {t : Nat} (ht : t % 2 = 1) (h : round d n ⟨some (d - 1), false⟩ ⟨d - 1, .min⟩ x i) : (strict d t).run d n x i fun _ => none := by
  rw [strict, if_neg (by omega)]; exact ⟨h, rfl⟩

/-- With more than `d` machines it can hang: machine 0 has the only 0 and always hears it, the others never do. -/
theorem strict_hangs (hd : 0 < d) (hn : d < n) : Hangs d n (strict d) := by
  have h := round2_apart (split_round (enough hd 1 (by omega)) fun p : Fin n => decide (1 ≤ p.val))
  refine ⟨⟨fun _ q => decide (1 ≤ q.val), fun t p => if t % 2 = 0 then if decide (1 ≤ p.val) then some true else none else none, fun t => ?_⟩, ⟨0, by omega⟩, by simp⟩
  have : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases this with ht | ht
  · exact ⟨_, by simpa only [ht, if_true] using strict_decides ht h.2, fun _ => rfl⟩
  · exact ⟨_, by simpa only [ht, if_neg (show ¬ 1 = 0 by decide)] using strict_takes ht h.1, fun _ => rfl⟩

/-- With more than `d` machines two can disagree: machine 0 misses the only 0 and decides 1. It misses it again and takes input 1, while the others take 0. Then all miss the only 1 and decide 0. -/
theorem strict_disagrees (hd : 0 < d) (hn : d < n) : Disagrees d n (strict d) := by
  have lose := enough hd 1 (show d * 1 < n by omega)
  have one := round2_apart (split_round lose fun p : Fin n => decide (p.val = 0))
  have zero (a : Fin n → Bool) (ha : ∀ q, 1 ≤ q.val → a q = false) := round2_apart (zero_round 1 lose ha)
  refine ⟨⟨fun t q => if t ≤ 1 then decide (1 ≤ q.val) else if t ≤ 3 then decide (q.val = 0) else false,
    fun t p => if t = 0 then if decide (p.val = 0) then some true else none else if t % 2 = 0 then some false else none, fun t => ?_⟩, 2, ⟨0, by omega⟩, 0, ⟨0, by omega⟩, rfl, rfl⟩
  match t with
  | 0 => exact ⟨_, strict_decides rfl one.2, fun _ => rfl⟩
  | 1 => exact ⟨_, strict_takes rfl one.1, fun _ => rfl⟩
  | 2 => exact ⟨_, strict_decides rfl (zero _ (by simp; omega)).2, fun _ => rfl⟩
  | 3 => exact ⟨_, strict_takes rfl (zero _ (by simp; omega)).1, fun _ => rfl⟩
  | t + 4 =>
    have late (k) : ¬ t + 4 + k ≤ 1 ∧ ¬ t + 4 + k ≤ 3 := by omega
    have : (t + 4) % 2 = 0 ∨ (t + 4) % 2 = 1 := by omega
    rcases this with ht | ht
    · exact ⟨_, by simpa [ht] using strict_decides ht (zero (fun _ => false) (by simp)).2, by simp⟩
    · exact ⟨_, by simpa [ht] using strict_takes ht (zero (fun _ => false) (by simp)).1, by simp⟩

/-! ### Second example -/

/-- Everybody hears more than `1/d` of all machines, takes the smallest input as its new one, and votes if it heard only one value. Then everybody hears more than `(d-1)/d` and decides a vote it heard, if any. -/
def thin (d : Nat) : Phase := .fork ⟨some 1, false⟩ ⟨1, .min⟩ ⟨1, .all⟩ none (some (.last ⟨some (d - 1), false⟩ ⟨0, .any⟩))

/-- Whoever hears more than `1/d` of all machines notes one input on a first list and one on a second. The network promises nothing here. Then all hear the same machines, and each takes a first note it heard as new input, if any. In another round everybody hears more than `(d-1)/d` and decides a second note it heard, if any. -/
def level (d : Nat) : Phase := .fork ⟨none, false⟩ ⟨1, .any⟩ ⟨1, .any⟩ (some (.last ⟨none, true⟩ ⟨0, .any⟩)) (some (.last ⟨some (d - 1), false⟩ ⟨0, .any⟩))

/-- Everybody hears more than `1/d` of all machines and votes for the smallest input. Then everybody hears more than `(d-1)/d` and decides if it heard votes for only one value. Inputs stay as they are. -/
def finish (d : Nat) : Phase := .apart none (some (.more ⟨some 1, false⟩ ⟨1, .min⟩ (.last ⟨some (d - 1), false⟩ ⟨d - 1, .all⟩)))

/-- The three phases in turn, for ever. -/
def cycle (d t : Nat) : Phase := if t % 3 = 0 then thin d else if t % 3 = 1 then level d else finish d

/-- It follows the rules of the language. -/
theorem cycle_legal (hd : 2 ≤ d) : Legal d (cycle d) := by
  constructor
  · intro t; unfold cycle; repeat' split
    all_goals simp [thin, level, finish, Phase.fits, Path.fits, Guard.fits, Guard.need]
    all_goals omega
  · have all_guards : ∀ t G, G ∈ (cycle d t).guards → G = ⟨0, .any⟩ ∨ G = ⟨1, .any⟩ ∨ G = ⟨1, .min⟩ ∨ G = ⟨1, .all⟩ ∨ G = ⟨d - 1, .all⟩ := by
      intro t G; unfold cycle; repeat' split
      all_goals simp [thin, level, finish, Phase.guards, Path.guards]
      all_goals grind
    intro s t G H hG hH
    rcases all_guards s G hG with rfl | rfl | rfl | rfl | rfl <;> rcases all_guards t H hH with rfl | rfl | rfl | rfl | rfl <;>
      simp [Guard.le, Guard.need] <;> omega

/-- If `thin` leaves somebody undecided, then fewer than `1/d` of all machines have new input 1. -/
theorem thin_undecided (hd : 0 < d) {p : Fin n} (h : (thin d).run d n (fun q => some (a q)) i c) (hp : c p = none) :
    ∃ b, i = (fun q => some (b q)) ∧ d * count b < n := by
  obtain ⟨_, z, ⟨S, ok, h⟩, rfl, T, okT, hT⟩ := h
  have blank := ((any_gives hd).mp (hT p)).2 hp
  have hi (q) := (min_gives (ok_hear.mp ok q)).mp (h q).1
  have hz (q) := (all_gives (ok_hear.mp ok q)).mp (h q).2
  refine ⟨_, funext hi, few_left (ok_hear.mp okT p) fun q hq => ?_⟩
  cases e : T p q with
  | false => rfl
  | true => simpa [blank q e] using (hz q true).mpr (of_decide_eq_true hq)

/-- If `level` leaves somebody undecided and there are at most `2d` machines, then at most one of them made notes. So nobody gets a new input, or all get the same. -/
theorem level_undecided (hd : 0 < d) (hn : n ≤ 2 * d) {p : Fin n} (h : (level d).run d n x i c) (hp : c p = none) :
    (∀ q, i q = none) ∨ ∃ v, ∀ q, i q = some v := by
  obtain ⟨w, z, ⟨_, _, h⟩, ⟨S, ok, hS⟩, T, okT, hT⟩ := h
  have blank := ((any_gives hd).mp (hT p)).2 hp
  have both (q) (hq : z q = none) : w q = none := by
    have ⟨hw, hz⟩ := h q; rw [hq] at hz
    cases e : w q with
    | none => rfl
    | some v => rw [e] at hw; exact absurd hw (hz v)
  have few := few_left (ok_hear.mp okT p) (Q := fun q => w q != none) fun q hq => by
    cases e : T p q with
    | false => rfl
    | true => simp [both q (blank q e)] at hq
  have few := Nat.lt_of_mul_lt_mul_left (show d * count (fun q => w q != none) < d * 2 by omega)
  obtain ⟨v, hv⟩ := one_value (Nat.le_of_lt_succ few)
  have hS (q) := (any_gives hd).mp (hS q)
  rcases Classical.em (∃ q, i q = none) with ⟨q, hq⟩ | h
  · left; intro q'
    have hq := (hS q).2 hq
    cases e : i q' with
    | none => rfl
    | some u => obtain ⟨r, hr, e⟩ := (hS q').1 u e; simp [hq r (ok.2 rfl q q' ▸ hr)] at e
  · right; refine ⟨v, fun q => ?_⟩
    cases e : i q with
    | none => exact absurd ⟨q, e⟩ h
    | some u => obtain ⟨r, _, e⟩ := (hS q).1 u e; rw [hv r u e]

/-- `finish` makes everybody decide if fewer than `1/d` of all machines have input 1, or if all have the same input. -/
theorem finish_decides (h : (finish d).run d n (fun q => some (a q)) i c) (ha : d * count a < n ∨ ∃ v, ∀ q, a q = v) (p : Fin n) : c p ≠ none := by
  obtain ⟨_, z, ⟨S, ok, hS⟩, T, okT, hT⟩ := h
  have ok := ok_hear.mp ok
  have hz := funext fun q => (min_gives (ok q)).mp (hS q)
  have hT := (all_gives (ok_hear.mp okT p)).mp (hz ▸ hT p)
  have same_vote : ∃ v, ∀ q, decide (∀ r, S q r = true → a r = true) = v := by
    rcases ha with ha | ⟨v, ha⟩
    · refine ⟨false, fun q => decide_eq_false fun hq => ?_⟩
      have := Nat.mul_le_mul_left d (count_mono hq); have := ok q; omega
    · refine ⟨v, fun q => ?_⟩
      cases v <;> simp [ha, exists_of_share (ok q)]
  obtain ⟨v, hv⟩ := same_vote
  intro hp; simpa [hp] using (hT v).mpr fun q _ => hv q

/-- With at most `2d` machines everybody decides within the first three phases. -/
theorem cycle_decides (hd : 0 < d) (hn : n ≤ 2 * d) (r : Run d n (cycle d)) (p : Fin n) : ∃ t, t < 3 ∧ r.decide t p ≠ none := by
  apply Classical.byContradiction; intro h
  have h (t) (ht : t < 3) : r.decide t p = none := Classical.byContradiction fun e => h ⟨t, ht, e⟩
  obtain ⟨_, h0, e0⟩ := r.step 0
  obtain ⟨_, h1, e1⟩ := r.step 1
  obtain ⟨_, h2, _⟩ := r.step 2
  obtain ⟨b, rfl, hb⟩ := thin_undecided hd h0 (h 0 (by omega))
  refine finish_decides h2 ?_ p (h 2 (by omega))
  rcases level_undecided hd hn h1 (h 1 (by omega)) with hj | ⟨v, hj⟩
  · left; rwa [show r.input 2 = b from funext fun q => by simp [e1, hj, e0]]
  · right; exact ⟨v, fun q => by simp [e1, hj]⟩

/-- With more than `2d` machines there is a run in which nobody ever decides. Before `thin` and `finish` only machine 0 has input 0, before `level` only machines 0 and 1 have input 1.
In `thin` only these two vote and in `level` only they make a note, one a 0 and the other a 1. Everybody misses both when it could decide, and hears both when it takes a new input. In `finish` everybody hears votes for 0 and for 1. -/
theorem cycle_hangs (hd : 2 ≤ d) (hn : 2 * d < n) : ∃ r : Run d n (cycle d), ∀ t p, r.decide t p = none := by
  have hd0 : 0 < d := by omega
  have lose : 1 * n < d * (n - 1) := Nat.lt_of_lt_of_le (show 1 * n < 2 * (n - 1) by omega) (Nat.mul_le_mul_right _ hd)
  have zero : ∃ q : Fin n, q.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have one : ∃ q : Fin n, q.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have two : ∃ q : Fin n, q.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have h0 : (thin d).run d n (fun q => some (decide (1 ≤ q.val))) (fun q => some (decide (q.val ≤ 1))) fun _ => none :=
    ⟨_, _, split_round lose fun p => decide (p.val ≤ 1), rfl, blank_round hd0 hn _ (by simp; omega)⟩
  have h1 : (level d).run d n (fun q => some (decide (q.val ≤ 1))) (fun q => some (decide (1 ≤ q.val))) fun _ => none := by
    let w : Fin n → Vote := fun p => if p.val ≤ 1 then some (decide (1 ≤ p.val)) else none
    suffices note : ∀ p : Fin n, (Guard.mk 1 .any).gives d n (heard (fun q => some (decide (q.val ≤ 1))) fun _ => decide (p.val ≤ 1)) (w p) from
      ⟨w, w, ⟨_, by simp [Net.ok], fun p => ⟨note p, note p⟩⟩,
      ⟨fun _ _ => true, by simp [Net.ok], fun p => (any_gives hd0).mpr (by simp [w]; grind)⟩, blank_round hd0 hn _ (by simp [w]; omega)⟩
    intro p; by_cases hp : p.val ≤ 1
    · have all : 1 * n < d * count fun _ : Fin n => true := by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right hd (by omega)
      have take := any_takes (a := fun q => decide (q.val ≤ 1)) all
      by_cases h0 : p.val = 0
      · simpa [w, h0] using take ⟨2, by omega⟩ rfl
      · simpa [w, hp, show 1 ≤ p.val by omega] using take ⟨0, by omega⟩ rfl
    · simpa [w, hp] using nothing_gives ⟨1, .any⟩ (by simp)
  have h2 : (finish d).run d n (fun q => some (decide (1 ≤ q.val))) (fun _ => none) fun _ => none :=
    ⟨rfl, _, (round2_apart (split_round lose fun p => decide (1 ≤ p.val))).1, (round2_apart (split_round (enough hd0 1 (by omega)) fun _ => false)).2⟩
  refine ⟨⟨fun t q => if t % 3 = 1 then decide (q.val ≤ 1) else decide (1 ≤ q.val), fun _ _ => none, fun t => ?_⟩, fun _ _ => rfl⟩
  have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases this with h | h | h
  · simpa [cycle, h, show (t + 1) % 3 = 1 by omega] using ⟨_, h0, by simp⟩
  · simpa [cycle, h, show (t + 1) % 3 = 2 by omega] using ⟨_, h1, by simp⟩
  · simpa [cycle, h, show (t + 1) % 3 = 0 by omega] using ⟨_, h2, by simp⟩

/-! ### Finer rules of the paper -/

/-- The first example obeys all three. -/
theorem strict_rules (d : Nat) : (∀ t, (strict d t).once ∧ (strict d t).noMinAll) ∧ SharesUsed (strict d) := by
  refine ⟨fun t => by unfold strict; split <;> simp [Phase.once, Phase.noMinAll], fun t w c hw hc => ⟨0, ⟨d - 1, .all⟩, by simp [strict, Phase.guards, Path.guards], ?_⟩⟩
  unfold strict at hw; split at hw <;> simp [Phase.nets, Path.nets] at hw <;> subst hw <;> simpa [Guard.need] using hc

/-- The second breaks RT in its first phase. -/
theorem cycle_breaks_RT (d : Nat) : ¬ (cycle d 0).noMinAll := by simp [cycle, thin, Phase.noMinAll]
/-- It obeys the other two. -/
theorem cycle_rules (d : Nat) : (∀ t, (cycle d t).once) ∧ SharesUsed (cycle d) := by
  refine ⟨fun t => by unfold cycle; repeat' split
                      all_goals simp [thin, level, finish, Phase.once], fun t w c hw hc => ?_⟩
  have : c = 1 ∨ c = d - 1 := by
    unfold cycle at hw; repeat' split at hw
    all_goals simp [thin, level, finish, Phase.nets, Path.nets] at hw
    all_goals rcases hw with rfl | rfl | rfl <;> simp at hc <;> omega
  rcases this with rfl | rfl
  · exact ⟨0, ⟨1, .min⟩, by simp [cycle, thin, Phase.guards], rfl⟩
  · exact ⟨2, ⟨d - 1, .all⟩, by simp [cycle, finish, Phase.guards, Path.guards], rfl⟩

/-! ### The two claims -/

/-- The first example in full: it works with up to `d` machines, and with any larger number both halves of consensus fail. -/
theorem strict_exactly (hd : 2 ≤ d) : Legal d (strict d) ∧ ∀ n, (n ≤ d → Solves d n (strict d)) ∧
    (d < n → Disagrees d n (strict d) ∧ Hangs d n (strict d)) :=
  ⟨strict_legal hd, fun _ => ⟨strict_solves, fun h => ⟨strict_disagrees (by omega) h, strict_hangs (by omega) h⟩⟩⟩

/-- The second example in full: it can hang exactly when there are more than `2d` machines. -/
theorem cycle_exactly (hd : 2 ≤ d) : Legal d (cycle d) ∧ ∀ n, (Hangs d n (cycle d) ↔ 2 * d < n) := by
  refine ⟨cycle_legal hd, fun n => ⟨fun ⟨r, p, h⟩ => ?_, fun hn => ?_⟩⟩
  · apply Nat.lt_of_not_le; intro hn
    obtain ⟨t, _, ht⟩ := cycle_decides (by omega) hn r p; exact ht (h t)
  · obtain ⟨r, h⟩ := cycle_hangs hd hn; exact ⟨r, ⟨0, by omega⟩, fun t => h t _⟩

/-- Checking up to `d` machines is not enough. -/
theorem one_fewer_is_not_enough (d : Nat) (hd : 2 ≤ d) : ∃ A, Legal d A ∧ (∀ n, 0 < n → n ≤ d → Solves d n A) ∧ ¬ Solves d (d + 1) A :=
  have ⟨legal, h⟩ := strict_exactly hd
  ⟨_, legal, fun n _ => (h n).1, fun s => s.1 ((h (d + 1)).2 (Nat.lt_succ_self d)).1⟩

/-- Termination on its own can hold with up to `2d` machines and fail with `2d+1`. The example is `cycle`. It breaks the authors' rule RT (`cycle_breaks_RT`),
and two machines can decide differently in it (`cycle_disagrees` in Extra.lean). So a check of both properties with `d + 1` machines still rejects it. -/
theorem termination_alone_needs_more (d : Nat) (hd : 2 ≤ d) : ∃ A, Legal d A ∧ (∀ n, 0 < n → n ≤ 2 * d → ¬ Hangs d n A) ∧ Hangs d (2 * d + 1) A :=
  have ⟨legal, h⟩ := cycle_exactly hd
  ⟨_, legal, fun n _ hn hang => by have := (h n).mp hang; omega, (h _).mpr (Nat.lt_succ_self _)⟩

end Machines
