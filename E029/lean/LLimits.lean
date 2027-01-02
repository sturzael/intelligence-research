import Examples
import Paxos
/-!
Where `led_cutoff` stops being true. Lean 4.24.0, no Mathlib.

* One machine fewer is not enough. For every `d ≥ 2` there are legal algorithms that solve consensus with up to `d` machines and with no larger number: one without leaders (`led_strict_exactly`, the
  first example of Examples.lean), and one that is Paxos with leader and timestamps but decides too early (`hasty_exactly`). For `d = 2` this is Paxos in which one vote is enough to decide.
* The side condition `d ≤ n ∨ light` is needed. For every `d ≥ 3` a legal algorithm solves consensus with `d` or more machines, but with `2, …, d - 1` machines two can decide differently (`small_exactly`).
* With one machine nothing can go wrong (`one_covered`). So a check with `d + 1` machines covers exactly `n = 1` and `n ≥ d` (`covered_exactly`).
-/
namespace Machines
variable {d n : Nat}
open Search (latest_unique)

/-! ### The basic language inside the full one -/

/-- Everybody sends to everybody. -/
def Net.link (w : Net) : Link := ⟨.all, w, false⟩
def Path.lift : Path → Line
  | last w G => .last w.link G
  | more w G rest => .more w.link G rest.lift
def Phase.lift : Phase → Stage
  | stem w G rest => .stem w.link G rest.lift
  | fork w G H a b => .fork w.link G H (a.map Path.lift) (b.map Path.lift)
  | apart a b => .apart (a.map Path.lift) (b.map Path.lift)

theorem Net.link_round2 {w : Net} {l : Fin n} {G H : Guard} {x y z : Fin n → Vote} : w.link.round2 d n l G H (heard x) y z ↔ Machines.round2 d n w G H x y z := by
  have e : ∀ S, w.link.counts l S = S := fun S => Link.counts_all (by simp [link]) S
  simp only [Link.round2, Link.ok, e, Machines.round2, Net.ok]; simp [link]
theorem Net.link_round {w : Net} {l : Fin n} {G : Guard} {x y : Fin n → Vote} : w.link.round d n l G (heard x) y ↔ Machines.round d n w G x y := by
  rw [Link.round_iff, link_round2, round_iff]
theorem Path.lift_run {l : Fin n} : ∀ (P : Path) {x y : Fin n → Vote}, P.lift.run d n l (heard x) y ↔ P.run d n x y
  | last .., _, _ => Net.link_round
  | more _ _ rest, _, _ => by simp only [lift, Line.run, run, Net.link_round, rest.lift_run]
/-- A phase of the basic language does the same in the full language, whoever leads. -/
theorem Phase.lift_run {l : Fin n} (A : Phase) {x i c : Fin n → Vote} : A.lift.run d n l (heard x) i c ↔ A.run d n x i c := by
  induction A generalizing x with
  | stem w G rest ih => simp only [lift, Stage.run, run, Net.link_round, ih]
  | fork w G H a b => cases a <;> cases b <;> simp only [lift, Option.map, Stage.run, run, Net.link_round2, Path.lift_run]
  | apart a b => cases a <;> cases b <;> simp only [lift, Option.map, Stage.run, run, Path.lift_run]

theorem Path.lift_fits : ∀ (P : Path) {b : Bool}, P.fits d b → P.lift.fits d false b
  | last .., _, h => ⟨⟨h, by simp [Net.link], by simp [Net.link], by simp⟩, by simp [Net.link]⟩
  | more _ _ rest, _, h => ⟨⟨h.1, by simp [Net.link], by simp [Net.link], by simp⟩, rest.lift_fits h.2⟩
theorem Path.lift_first (P : Path) : P.lift.first = .all := by cases P <;> rfl
theorem Path.lift_guards : ∀ P : Path, P.lift.guards = P.guards
  | last .. => rfl
  | more _ _ rest => by simp only [lift, Line.guards, guards, rest.lift_guards]
theorem Phase.lift_guards (A : Phase) : A.lift.guards = A.guards := by
  induction A with
  | stem w G rest ih => simp only [lift, Stage.guards, guards, ih]
  | fork w G H a b => cases a <;> cases b <;> simp [lift, Stage.guards, guards, Path.lift_guards]
  | apart a b => cases a <;> cases b <;> simp [lift, Stage.guards, guards, Path.lift_guards]
theorem Phase.lift_fits (A : Phase) {b : Bool} (h : A.fits d b) : A.lift.fits d false b := by
  have ends {a : Option Path} {b : Bool} (h : ∀ P, a = some P → P.fits d b) : ∀ P, a.map Path.lift = some P → P.fits d false b := fun P e => by
    obtain ⟨Q, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact Q.lift_fits (h Q e')
  have link {w : Net} {G : Guard} {b : Bool} (h : G.fits d b w) : w.link.fits d false b G := ⟨h, by simp [Net.link], by simp [Net.link], by simp⟩
  induction A generalizing b with
  | stem w G rest ih => exact ⟨link h.1, ih h.2⟩
  | fork w G H a c =>
    refine ⟨link h.1, link h.2.1, ends h.2.2.1, ends h.2.2.2, fun _ => ⟨by simp [Net.link], fun P e => ?_⟩⟩
    rcases e with e | e <;> obtain ⟨Q, _, rfl⟩ := Option.map_eq_some_iff.1 e <;> simp [Q.lift_first]
  | apart a c => exact ⟨ends h.1, ends h.2⟩
/-- A legal algorithm of the basic language is legal in the full one. -/
theorem lift_legal {A : Nat → Phase} (h : Legal d A) : LedLegal d false fun t => (A t).lift :=
  ⟨fun t => (A t).lift_fits (h.1 t), fun s t G H => by simp only [Phase.lift_guards]; exact h.2 s t G H⟩

/-- A run in the full language is one in the basic language, … -/
def LedRun.basic {A : Nat → Phase} (r : LedRun d n false fun t => (A t).lift) : Run d n A :=
  ⟨r.input, r.decide, fun t => have ⟨i, h, e⟩ := r.step t; ⟨i, (A t).lift_run.1 h, fun p => (e p).1⟩⟩
/-- … and the other way round. -/
theorem Run.led {A : Nat → Phase} (r : Run d n A) (hn : 0 < n) : ∃ r' : LedRun d n false fun t => (A t).lift, r'.decide = r.decide := by
  obtain ⟨i, h⟩ := Classical.skolem.1 r.step
  refine ⟨⟨r.input, fun t => Nat.rec (fun _ => 0) (fun t τ => stamp t τ (i t)) t, fun _ => ⟨0, hn⟩, r.decide, fun _ => rfl, fun t => ⟨i t, (A t).lift_run.2 (h t).1, fun p => ⟨(h t).2 p, rfl⟩⟩⟩, rfl⟩
/-- Nothing changes for the algorithms of the basic language. -/
theorem lift_same {A : Nat → Phase} (hn : 0 < n) : (LedDisagrees d n false (fun t => (A t).lift) ↔ Disagrees d n A) ∧ (LedHangs d n false (fun t => (A t).lift) ↔ Hangs d n A) := by
  refine ⟨⟨fun ⟨r, h⟩ => ⟨r.basic, h⟩, fun ⟨r, h⟩ => ?_⟩, ⟨fun ⟨r, h⟩ => ⟨r.basic, h⟩, fun ⟨r, h⟩ => ?_⟩⟩ <;>
  · obtain ⟨r', e⟩ := r.led hn; exact ⟨r', by rw [e]; exact h⟩

/-- **One fewer is not enough**, without leaders: this algorithm works with up to `d` machines, and with any larger number both halves of consensus fail. -/
theorem led_strict_exactly (hd : 2 ≤ d) : LedLegal d false (fun t => (strict d t).lift) ∧ ∀ n, 0 < n → (n ≤ d → LedSolves d n false fun t => (strict d t).lift) ∧
    (d < n → LedDisagrees d n false (fun t => (strict d t).lift) ∧ LedHangs d n false fun t => (strict d t).lift) := by
  obtain ⟨legal, h⟩ := strict_exactly hd
  refine ⟨lift_legal legal, fun n hn => ?_⟩
  obtain ⟨dis, hang⟩ := lift_same (d := d) (A := strict d) hn
  exact ⟨fun le => ⟨fun b => ((h n).1 le).1 (dis.1 b), fun b => ((h n).1 le).2 (hang.1 b)⟩, fun lt => ⟨dis.2 ((h n).2 lt).1, hang.2 ((h n).2 lt).2⟩⟩

/-! ### Paxos that decides too early -/

/-- Like Paxos, but the leader waits for more than `(d-1)/d` of all machines, and a machine decides as soon as it has one vote. Phase 1 is good.
For `d = 2` this is Paxos except for that one vote. -/
def hasty (d t : Nat) : Stage := ballot (d - 1) 0 (t == 1)
example : hasty 2 = fun t => ballot 1 0 (t == 1) := rfl
theorem hasty_legal (hd : 0 < d) (stamped : Bool) : LedLegal d stamped (hasty d) := ballot_legal (by omega) (.inl rfl) _ _

/-- With at most `d` machines the leader has to hear everybody. So only the latest input of all, `w`, can be written or decided. In a good phase all decide it. -/
theorem hasty_phase (hd : 0 < d) (hn : n ≤ d) {good : Bool} {l : Fin n} {a : Fin n → Bool} {τ : Fin n → Nat} {w : Bool} (top : Latest a τ (fun _ => true) w) {i c : Fin n → Vote}
    (r : (ballot (d - 1) 0 good).run d n l (latest a τ) i c) : (∀ p v, i p = some v → v = w) ∧ (∀ p v, c p = some v → v = w) ∧ (good = true → ∀ p, c p = some w) := by
  obtain ⟨y, conv, i, z, cast, rfl, last⟩ := r
  have fit : (Link.mk .cast ⟨none, false⟩ good).fits d false false ⟨0, .any⟩ := by simp [Link.fits, Guard.fits, Guard.need, hd]
  obtain ⟨W, -, lead, hW⟩ := (Link.round2_cast hd fit fit rfl (says_heard y l)).1 cast
  -- what the leader takes
  have cand : (∀ v, y l = some v → v = w) ∧ (good = true → y l = some w) := by
    obtain ⟨S, ok, g⟩ := conv
    have g := g l; rw [Link.counts_all (by simp)] at g; simp only [ne_eq, not_true, and_false, if_false] at g
    have sum : latest a τ (S l) false + latest a τ (S l) true ≤ count (S l) := by
      unfold latest; split <;> split <;> first | omega | (next h h' => cases latest_unique h h')
    have full (h : (d - 1) * n < d * count (S l)) : S l = fun _ => true := funext (all_of_most hn h)
    constructor
    · intro v e; rw [e] at g
      have h := full (Nat.lt_of_lt_of_le (by simpa [Guard.need] using g.1) (Nat.mul_le_mul_left d sum))
      have pos : 0 < latest a τ (S l) v := Guard.allows.pos g
      unfold latest at pos; split at pos
      · next h' => rw [h] at h'; exact latest_unique h' top
      · cases pos
    · intro hg
      have big := ok.1 (d - 1) (by simp [quorum, hg]) l fun _ => rfl
      have h := full big
      have take := takes_latest (q := d - 1) big (by rw [h]; exact top)
      cases e : y l with
      | none => rw [e] at g; exact absurd take (g w)
      | some v =>
        rw [e] at g; have pos : 0 < latest a τ (S l) v := Guard.allows.pos g
        unfold latest at pos; split at pos
        · next h' => rw [h] at h'; rw [latest_unique h' top]
        · cases pos
  have hz : ∀ p v, z p = some v → v = w := fun p v e => by
    rw [(hW p).2, (hW p).1] at e; split at e
    · exact cand.1 v e
    · cases e
  refine ⟨fun p v e => hz p v (by rw [(hW p).2]; exact e), fun p v e => ?_, fun hg p => ?_⟩
  · obtain ⟨q, hq⟩ := Link.round_values last e; exact hz q v hq
  · have all : z = fun _ => some w := funext fun q => by rw [(hW q).2, (hW q).1, if_pos (lead hg q), cand.2 hg]
    obtain ⟨S, ok, g⟩ := last
    have g := g p; rw [Link.counts_all (by simp), all] at g; simp only [reduceCtorEq, false_and, if_false] at g
    obtain ⟨q, hq⟩ := exists_of_share (ok.1 (d - 1) (by simp [quorum, hg]) p (by simp))
    cases e : c p with
    | none => rw [e] at g; exact absurd ((any_gives hd).1 g |>.2 rfl q hq) (by simp)
    | some v => rw [e] at g; obtain ⟨_, _, e⟩ := ((any_gives hd).1 g).1 v rfl; rw [← e]

/-- With at most `d` machines the latest input of all never changes. So it solves consensus. -/
theorem hasty_solves (hd : 0 < d) (hn : n ≤ d) : LedSolves d n true (hasty d) := by
  have keep (r : LedRun d n true (hasty d)) : ∃ w, ∀ t, Latest (r.input t) (r.time t) (fun _ => true) w := by
    obtain ⟨w, h⟩ := latest_exists (r.input 0) (r.time 0) (S := fun _ => true) (q := r.leader 0) rfl
    refine ⟨w, fun t => ?_⟩
    induction t with
    | zero => exact h
    | succ t ih =>
      obtain ⟨i, run, e1, e2⟩ := r.step' t
      have only := (hasty_phase hd hn ih run).1
      have old := r.old t
      rw [e1, e2]
      by_cases e : ∃ p, i p ≠ none
      · obtain ⟨p, hp⟩ := e
        have new (q) (h : i q ≠ none) : i q = some w := by
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h; rw [hv, only q v hv]
        refine ⟨p, rfl, by simp [next, new p hp], fun q _ => ?_⟩
        by_cases hq : i q = none
        · left; simp [stamp, hq, hp]; exact Nat.lt_succ_of_le (old q)
        · right; refine ⟨by simp [stamp, hq, hp], ?_⟩; simp [next, new q hq]
      · have e : i = fun _ => none := funext fun p => Classical.byContradiction fun h => e ⟨p, h⟩
        subst e; simpa [next, stamp] using ih
  constructor
  · rintro ⟨r, t, p, s, q, h0, h1⟩
    obtain ⟨w, h⟩ := keep r
    obtain ⟨_, run0, -⟩ := r.step' t; obtain ⟨_, run1, -⟩ := r.step' s
    have e0 := (hasty_phase hd hn (h t) run0).2.1 p _ h0
    have e1 := (hasty_phase hd hn (h s) run1).2.1 q _ h1
    rw [← e1] at e0; cases e0
  · rintro ⟨r, p, hp⟩
    obtain ⟨w, h⟩ := keep r
    obtain ⟨_, run, -⟩ := r.step' 1
    have := (hasty_phase hd hn (h 1) run).2.2 rfl p
    rw [hp 1] at this; cases this

/-- With more than `d` machines two can disagree. Machine 0 has input 0, all others 1. In phase 0 the leader hears everybody and takes the 0, but only machine 0 gets it. It has one vote, its own, and decides 0.
In phase 1, the good one, the leader hears all but machine 0. That is enough, so it takes the 1, and all decide 1. -/
theorem hasty_disagrees (hd : 0 < d) (hn : d < n) : LedDisagrees d n true (hasty d) := by
  let a : Fin n → Bool := fun q => decide (1 ≤ q.val)
  let first : Fin n → Bool := fun p => decide (p.val = 0)
  have one : 0 < count first := count_pos.2 ⟨⟨0, by omega⟩, by simp [first]⟩
  have p0 := ballot_goes (q := d - 1) (k := 0) (d := d) (good := false) (l := ⟨0, by omega⟩) (X := inputs true a fun _ => 0) (S := fun _ => true) (W := first) (D := first) (v := false) (by omega)
    (by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    (takes_latest (by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) ⟨⟨0, by omega⟩, rfl, by simp [a], by simp⟩)
    (by rw [Nat.zero_mul]; exact Nat.mul_pos hd one) nofun
  let i : Fin n → Vote := fun p => if first p then some false else none
  have most : (d - 1) * n < d * count a := by rw [show count a = n - 1 from count_from n 1]; exact enough hd 1 (by omega)
  have p1 := ballot_goes (q := d - 1) (k := 0) (d := d) (good := true) (l := ⟨1, by omega⟩) (X := inputs true (next a i) (stamp 0 (fun _ => 0) i)) (S := a) (W := fun _ => true) (D := fun _ => true) (v := true) (by omega)
    most (takes_latest most ⟨⟨1, by omega⟩, by simp [a], by simp [next, i, first, a], fun r hr => .inr ?_⟩) (by rw [count_true, Nat.zero_mul]; exact Nat.mul_pos hd (by omega)) (by simp)
  · obtain ⟨D, rest⟩ := goes_total (hasty_legal hd true) (by omega : 0 < n) 2 (next (next a i) fun _ => some true) (stamp 1 (stamp 0 (fun _ => 0) i) fun _ => some true)
    obtain ⟨r, -, e⟩ := (Goes.cons (A := hasty d) (k := 0) p0 (Goes.cons (A := hasty d) (k := 1) (by simpa using p1) rest)).run_from
    exact ⟨r, 0, ⟨0, by omega⟩, 1, ⟨0, by omega⟩, by rw [e]; rfl, by rw [e]; rfl⟩
  · have hr : 1 ≤ r.val := by simpa [a] using hr
    simp [stamp, next, i, first, a, show ¬ r.val = 0 by omega, hr]

/-- **One fewer is not enough**, with leaders and timestamps: Paxos that decides with one vote works with up to `d` machines and with no larger number. For `d = 2`: with one and two machines, and never from three on. -/
theorem hasty_exactly (hd : 2 ≤ d) : LedLegal d true (hasty d) ∧ ∀ n, LedSolves d n true (hasty d) ↔ n ≤ d :=
  ⟨hasty_legal (by omega) true, fun n => ⟨fun h => Nat.le_of_not_lt fun lt => h.1 (hasty_disagrees (by omega) lt), hasty_solves (by omega)⟩⟩
/-- Checking up to `d` machines is not enough, with or without timestamps. -/
theorem led_one_fewer_is_not_enough (d : Nat) (hd : 2 ≤ d) (stamped : Bool) : ∃ A, LedLegal d stamped A ∧ (∀ n, 0 < n → n ≤ d → LedSolves d n stamped A) ∧ ∀ n, d < n → ¬ LedSolves d n stamped A := by
  cases stamped with
  | true => exact ⟨_, (hasty_exactly hd).1, fun n _ => ((hasty_exactly hd).2 n).2, fun n lt h => absurd (((hasty_exactly hd).2 n).1 h) (Nat.not_le.2 lt)⟩
  | false =>
    obtain ⟨legal, h⟩ := led_strict_exactly hd
    exact ⟨_, legal, fun n hn => (h n hn).1, fun n lt s => s.1 ((h n (by omega)).2 lt).1⟩

/-! ### Fewer than `d` machines

With fewer than `d` machines one vote is more than the share `1/d`. So what a `conv` round leaves with the leader can pass a guard that it never passes in larger systems. -/

/-- All send their inputs to the leader, who takes one. Then all send that field, and whoever hears values from more than `1/d` of all machines decides one. -/
def whisper : Stage := .apart none <| some <| .more ⟨.conv, ⟨none, false⟩, false⟩ ⟨0, .any⟩ <| .last ⟨.all, ⟨none, false⟩, false⟩ ⟨1, .any⟩
/-- All hear the same machines, more than `(d-1)/d` of all. Everybody takes the latest input it heard, or, without timestamps, the smallest. So all get the same input. -/
def align (d : Nat) (stamped : Bool) : Stage := .apart (some (.last ⟨.all, ⟨some (d - 1), true⟩, false⟩ ⟨d - 1, if stamped then .any else .min⟩)) none
/-- Everybody hears more than `(d-1)/d` of all machines and decides the same kind of value. -/
def settle (d : Nat) (stamped : Bool) : Stage := .apart none (some (.last ⟨.all, ⟨some (d - 1), false⟩, false⟩ ⟨d - 1, if stamped then .any else .min⟩))
/-- First `whisper`, then `align`, then `settle` for ever. -/
def murmur (d : Nat) (stamped : Bool) : Nat → Stage | 0 => whisper | 1 => align d stamped | _ => settle d stamped

theorem murmur_legal (hd : 2 ≤ d) (stamped : Bool) : LedLegal d stamped (murmur d stamped) := by
  have all_guards : ∀ t G, G ∈ (murmur d stamped t).guards → G = ⟨0, .any⟩ ∨ G = ⟨1, .any⟩ ∨ G = ⟨d - 1, if stamped then .any else .min⟩ := fun t G => by
    match t with
    | 0 => simp [murmur, whisper, Stage.guards, Line.guards]; rintro (h | h) <;> simp [h]
    | 1 => simp [murmur, align, Stage.guards, Line.guards]; exact fun h => .inr (.inr h)
    | t + 2 => simp [murmur, settle, Stage.guards, Line.guards]; exact fun h => .inr (.inr h)
  refine ⟨fun t => ?_, fun s t G H hG hH => ?_⟩
  · match t with
    | 0 => simp [murmur, whisper, Stage.fits, Line.fits, Link.fits, Guard.fits, Guard.need]; omega
    | 1 => cases stamped <;> simp [murmur, align, Stage.fits, Line.fits, Link.fits, Guard.fits, Guard.need] <;> omega
    | t + 2 => cases stamped <;> simp [murmur, settle, Stage.fits, Line.fits, Link.fits, Guard.fits, Guard.need] <;> omega
  · rcases all_guards s G hG with rfl | rfl | rfl <;> rcases all_guards t H hH with rfl | rfl | rfl <;> cases stamped <;> simp [Guard.le, Guard.need] <;> omega

/-- Whoever hears the group `S`, more than `(d-1)/d` of all machines, takes the value that this group has, and there is only one. -/
theorem picks_one (stamped : Bool) {k : Nat} {a S : Fin n → Bool} {τ : Fin n → Nat} (hS : k * n < d * count S) :
    ∃ v, (∃ q, S q = true ∧ a q = v) ∧ ∀ u, (Guard.mk k (if stamped then .any else .min)).gives d n (inputs stamped a τ S) u ↔ u = some v := by
  cases stamped with
  | false =>
    refine ⟨decide (∀ q, S q = true → a q = true), ?_, fun u => min_gives hS⟩
    obtain ⟨q, hq⟩ := exists_of_share hS
    by_cases h : ∀ q, S q = true → a q = true
    · exact ⟨q, hq, by rw [h q hq, decide_eq_true h]⟩
    · obtain ⟨r, hr⟩ := Classical.not_forall.1 h
      obtain ⟨h1, h2⟩ := Classical.not_imp.1 hr
      exact ⟨r, h1, by simp [h, h2]⟩
  | true =>
    obtain ⟨q, hq⟩ := exists_of_share hS
    obtain ⟨v, h⟩ := latest_exists a τ hq
    have take : (Guard.mk k .any).allows d n (latest a τ S) v := takes_latest hS h
    have only (u) (h' : (Guard.mk k .any).allows d n (latest a τ S) u) : u = v := by
      have pos : 0 < latest a τ S u := Guard.allows.pos h'
      unfold latest at pos; split at pos
      · next l => exact latest_unique l h
      · cases pos
    obtain ⟨r, hr, e, _⟩ := id h
    refine ⟨v, ⟨r, hr, e⟩, fun u => ?_⟩
    simp only [inputs, if_true]
    cases u with
    | none => exact ⟨fun h => absurd take (h v), nofun⟩
    | some u => exact ⟨fun h => congrArg some (only u h), fun h => by cases h; exact take⟩

/-- After `align` all have one and the same input, somebody's. -/
theorem align_phase {stamped : Bool} {l : Fin n} {a : Fin n → Bool} {τ : Fin n → Nat} {i c : Fin n → Vote} (r : (align d stamped).run d n l (inputs stamped a τ) i c) :
    c = (fun _ => none) ∧ ∃ v, i = fun _ => some v := by
  obtain ⟨⟨S, ok, g⟩, rfl⟩ := r
  obtain ⟨v, -, h⟩ := picks_one (a := a) (τ := τ) stamped (ok.1 (d - 1) rfl l (by simp))
  refine ⟨rfl, v, funext fun p => ?_⟩
  have g := g p; rw [Link.counts_all (by simp), ok.2.1 rfl p l] at g
  exact (h _).1 (by simpa using g)
/-- In `settle` all decide the input that all have. -/
theorem settle_phase {stamped : Bool} {l : Fin n} {v : Bool} {τ : Fin n → Nat} {i c : Fin n → Vote} (r : (settle d stamped).run d n l (inputs stamped (fun _ => v) τ) i c) :
    i = (fun _ => none) ∧ c = fun _ => some v := by
  obtain ⟨rfl, ⟨S, ok, g⟩⟩ := r
  refine ⟨rfl, funext fun p => ?_⟩
  obtain ⟨w, ⟨_, _, rfl⟩, h⟩ := picks_one (a := fun _ : Fin n => v) (τ := τ) stamped (ok.1 (d - 1) rfl p (by simp))
  have g := g p; rw [Link.counts_all (by simp)] at g
  exact (h _).1 (by simpa using g)
/-- So after phase 1 nothing can go wrong: all later decisions are the same. -/
theorem murmur_late {stamped : Bool} (r : LedRun d n stamped (murmur d stamped)) : (∀ p, r.decide 1 p = none) ∧ ∃ v, ∀ t p, r.decide (t + 2) p = some v := by
  obtain ⟨i, run, e, -⟩ := r.step' 1
  obtain ⟨c, v, rfl⟩ := align_phase run
  have keep (t) : r.input (t + 2) = fun _ => v := by
    induction t with
    | zero => rw [e]; rfl
    | succ t ih =>
      obtain ⟨i, run, e, -⟩ := r.step' (t + 2)
      rw [ih] at run; obtain ⟨rfl, -⟩ := settle_phase run; rw [e, ih]; rfl
  refine ⟨fun p => by rw [c], v, fun t p => ?_⟩
  obtain ⟨i, run, -⟩ := r.step' (t + 2)
  rw [keep] at run; rw [(settle_phase run).2]

/-- **The side condition of `led_cutoff` is needed.** This algorithm follows the rules, with or without timestamps. With `d` or more machines it solves consensus, and so with `d + 1`. With `2, …, d - 1` machines it does not. -/
theorem small_exactly (hd : 2 ≤ d) (stamped : Bool) : LedLegal d stamped (murmur d stamped) ∧ (∀ n, d ≤ n → LedSolves d n stamped (murmur d stamped)) ∧
    ∀ n, 2 ≤ n → n < d → LedDisagrees d n stamped (murmur d stamped) := by
  have hd0 : 0 < d := by omega
  refine ⟨murmur_legal hd stamped, fun n hn => ?_, fun n hn lt => ?_⟩
  · have silent (r : LedRun d n stamped (murmur d stamped)) : ∀ p, r.decide 0 p = none := fun p => by
      obtain ⟨_, run, -⟩ := r.step' 0
      rw [ends_dead (.inl hn) (by rintro ⟨P, e, h⟩; cases e; exact absurd (h.2 rfl) (by decide)) (Stage.sides _ run).2]
    have when (r : LedRun d n stamped (murmur d stamped)) : ∃ w, ∀ t p v, r.decide t p = some v → v = w := by
      obtain ⟨h1, w, h⟩ := murmur_late r
      refine ⟨w, fun t p v e => ?_⟩
      match t with
      | 0 => rw [silent r] at e; cases e
      | 1 => rw [h1] at e; cases e
      | t + 2 => rw [h] at e; exact (Option.some.inj e).symm
    refine ⟨fun ⟨r, t, p, s, q, h0, h1⟩ => ?_, fun ⟨r, p, hp⟩ => ?_⟩
    · obtain ⟨w, h⟩ := when r; exact absurd ((h _ _ _ h0).trans (h _ _ _ h1).symm) (by decide)
    · obtain ⟨_, w, h⟩ := murmur_late r; have := h 0 p; rw [hp] at this; cases this
  · -- Machine 1 alone has input 1. It leads and hears only itself. Its one vote is enough, and all decide 1. Then all hear everybody, and the 0 wins.
    let a : Fin n → Bool := fun q => decide (q.val = 1)
    let l : Fin n := ⟨1, by omega⟩
    have hn0 : 0 < n := by omega
    have fit : Guard.fits d true ⟨none, false⟩ ⟨0, .any⟩ := by simp [Guard.fits, Guard.need, hd0]
    have p0 : whisper.run d n l (inputs stamped a fun _ => 0) (fun _ => none) fun _ => some true := by
      refine ⟨rfl, only l (some true), ⟨fun _ q => q == l, by simp [Link.ok], fun p => ?_⟩, ⟨fun _ _ => true, by simp [Link.ok], fun p => ?_⟩⟩
      · rw [Link.counts_all (by simp)]; split
        · next h => simp [only, h.2]
        · next h =>
          have hp : p = l := Classical.byContradiction fun e => h ⟨rfl, e⟩
          exact (Guard.gives_said hd0 rfl rfl (says_inputs stamped a (fun _ => 0) l).1).2 (by simp [only, hp, a, l])
      · rw [Link.counts_all (by simp)]; simp only [reduceCtorEq, false_and, if_false]
        have one : 0 < heard (only l (some true)) (fun _ => true) true := count_pos.2 ⟨l, by simp [only]⟩
        have := Nat.mul_le_mul_left d (show 1 ≤ heard (only l (some true)) (fun _ => true) false + heard (only l (some true)) (fun _ => true) true by omega)
        exact ⟨by simp only [Guard.need]; simp; omega, one⟩
    have full : (d - 1) * n < d * count fun _ : Fin n => true := by rw [count_true]; exact Nat.mul_lt_mul_of_pos_right (by omega) hn0
    obtain ⟨v, hv, take⟩ := picks_one (a := a) (τ := fun _ => 0) stamped full
    have v0 : v = false := by
      cases stamped with
      | false => exact Option.some.inj ((take _).1 ((min_gives full).2 (congrArg some (Eq.symm (by simp; exact ⟨⟨0, hn0⟩, by simp [a]⟩)))) |>.symm)
      | true => exact Option.some.inj ((take _).1 (takes_latest full ⟨⟨0, hn0⟩, rfl, by simp [a], by simp⟩) |>.symm)
    have p1 : (align d stamped).run d n l (inputs stamped a fun _ => 0) (fun _ => some false) fun _ => none := by
      refine ⟨⟨fun _ _ => true, ⟨fun c hc p _ => by cases hc; exact full, fun _ _ _ => rfl, by simp⟩, fun p => ?_⟩, rfl⟩
      rw [Link.counts_all (by simp)]; simpa using (take _).2 (by rw [v0])
    obtain ⟨D, rest⟩ := goes_total (murmur_legal hd stamped) hn0 2 (next a fun _ => some false) (stamp 1 (fun _ => 0) fun _ => some false)
    obtain ⟨_, _, start, -, step⟩ := id rest
    obtain ⟨_, _, run, -⟩ := step 2 (Nat.le_refl 2)
    rw [start] at run; have last := (settle_phase (v := false) run).2
    obtain ⟨r, -, e⟩ := (Goes.cons (A := murmur d stamped) (k := 0) p0 (Goes.cons (A := murmur d stamped) (k := 1) (by simpa [next, stamp] using p1) rest)).run_from
    exact ⟨r, 2, l, 0, l, by rw [e]; simp [last], by rw [e]; rfl⟩

/-! ### Exactly which numbers of machines are covered -/

/-- One machine cannot pass a round without a value unless its own message got lost. Then any message can get lost in this round, with any number of machines. -/
theorem one_loses {stamped f : Bool} {N : Nat} {k : Link} {G : Guard} {l : Fin 1} {l' : Fin N} {X : Sent 1} {X' : Sent N} {y : Fin 1 → Vote} (fk : k.fits d stamped f G)
    (hX : ∃ w, X (fun _ => true) w = 1 ∧ X (fun _ => true) (!w) = 0) (hX' : ∀ v, X' (fun _ => false) v = 0) (r : k.round d 1 l G X y) (h : y 0 = none) : k.round d N l' G X' fun _ => none := by
  have mine (q : Fin 1) : q = 0 := Subsingleton.elim _ _
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) fk.1.1
  have counts_true : k.counts l (fun _ => true) = fun _ => true := by funext q; simp [Link.counts, mine q, mine l]
  have takes : ∃ v, G.gives d 1 (X (k.counts l fun _ => true)) (some v) := by
    obtain ⟨w, h1, h0⟩ := hX
    refine ⟨w, ?_, ?_⟩
    · rw [counts_true]; have := fk.1.1; cases w <;> simp at h0 <;> simp [h0, h1, this]
    · rw [counts_true]; cases e : G.pred <;> cases w <;> simp at h0 <;> simp [h0, h1]
  obtain ⟨S, ok, g⟩ := r
  have g := g 0; simp only [mine l, ne_eq, not_true, and_false, if_false, h] at g
  have lost : S 0 = fun _ => false := by
    have : S 0 = (fun _ => true) ∨ S 0 = fun _ => false := by
      cases e : S 0 0
      · right; funext q; rw [mine q, e]
      · left; funext q; rw [mine q, e]
    refine this.resolve_left fun e => ?_
    obtain ⟨v, hv⟩ := takes
    rw [e] at g; rw [mine l] at hv; exact g v hv
  have none_heard : k.net.hear = none := by
    cases e : k.net.hear with
    | none => rfl
    | some c => have := ok.1 c e 0 fun _ => (mine l).symm; rw [lost] at this; simp [count] at this
  have no_lead : k.lead = false := Bool.eq_false_iff.2 fun e => by have := ok.2.2 e 0; rw [lost] at this; cases this
  refine ⟨fun _ _ => false, by simp [Link.ok, none_heard, no_lead], fun p => ?_⟩
  have e : k.counts l' (fun _ : Fin N => false) = fun _ => false := by funext q; simp [Link.counts]
  rw [e]; split
  · rfl
  · exact quiet_gives hX'
/-- The same for a whole line. -/
theorem Line.one_loses {stamped : Bool} {N : Nat} (hN : 0 < N) {l : Fin 1} {l' : Fin N} : ∀ (P : Line) {f : Bool} {X : Sent 1} {X' : Sent N} {g : Fin 1 → Vote}, P.fits d stamped f →
    (∃ w, X (fun _ => true) w = 1 ∧ X (fun _ => true) (!w) = 0) → (∀ v, X' (fun _ => false) v = 0) → P.run d 1 l X g → g 0 = none → P.run d N l' X' fun _ => none
  | last .., _, _, _, _, fP, hX, hX', r, h => Machines.one_loses fP.1 hX hX' r h
  | more k G rest, _, X, X', g, fP, hX, hX', ⟨y, r, r'⟩, h => by
    cases e : y 0 with
    | none =>
      obtain ⟨z, t⟩ := rest.total (l := l') fP.2 hN (heard fun _ => none)
      have : z = fun _ => none := funext fun p => Option.eq_none_iff_forall_ne_some.2 fun v e => by obtain ⟨_, h⟩ := rest.values t e; cases h
      exact ⟨_, Machines.one_loses fP.1 hX hX' r e, this ▸ t⟩
    | some w =>
      obtain ⟨y', t⟩ := Link.round_total (l := l') fP.1 hN X'
      refine ⟨y', t, rest.one_loses hN fP.2 ⟨w, ?_, ?_⟩ (says_heard y' l').2 r' h⟩
      · rw [heard, show (fun q : Fin 1 => true && y q == some w) = fun _ => true from funext fun q => by rw [Subsingleton.elim q 0, e]; simp, count_true]
      · exact count_zero.2 fun q => by rw [Subsingleton.elim q 0, e]; cases w <;> rfl
/-- **One machine is covered by any other number**, without a side condition. -/
theorem one_covered {stamped : Bool} {A : Nat → Stage} {N : Nat} (legal : LedLegal d stamped A) (hN : 0 < N) (h : LedSolves d N stamped A) : LedSolves d 1 stamped A := by
  refine ⟨fun ⟨r, t, p, s, q, h0, h1⟩ => ?_, fun ⟨r, p, hp⟩ => h.2 ?_⟩
  · obtain ⟨p, e0⟩ := led_decision_was_input r h0; obtain ⟨q, e1⟩ := led_decision_was_input r h1
    rw [Subsingleton.elim p q, e1] at e0; cases e0
  · obtain ⟨D, g, e⟩ := Goes.build (A := A) (d := d) (stamped := stamped) (k := 0) (a := fun _ : Fin N => false) (τ := fun _ => 0) (I := fun _ _ _ => True) (E := fun _ c => c ⟨0, hN⟩ = none) trivial fun t a τ _ _ => by
      obtain ⟨i, run, -⟩ := r.step' t
      have out : ends d N ⟨0, hN⟩ ((A t).side false) (inputs stamped a τ) fun _ => none := by
        have run := (Stage.sides _ run).2
        cases e : (A t).side false with
        | none => rfl
        | some P =>
          rw [e] at run
          have one : ∃ w, inputs stamped (r.input t) (r.time t) (fun _ => true) w = 1 ∧ inputs stamped (r.input t) (r.time t) (fun _ => true) (!w) = 0 := by
            have all : ∀ q, r.input t q = r.input t 0 := fun q => by rw [Subsingleton.elim q 0]
            refine ⟨r.input t 0, ?_⟩
            cases stamped with
            | false =>
              constructor
              · refine (count_congr fun q => ?_).trans (count_true 1); simp [all q]
              · refine count_zero.2 fun q => ?_; simp [all q]
            | true =>
              have top : Latest (r.input t) (r.time t) (fun _ => true) (r.input t 0) := ⟨0, rfl, rfl, fun q _ => .inr ⟨by rw [Subsingleton.elim q 0], by rw [all q]; cases r.input t 0 <;> simp⟩⟩
              constructor
              · simp [inputs, latest, top, count_true]
              · simp only [inputs, if_true, latest]; rw [if_neg fun h => by have := latest_unique h top; revert this; cases r.input t 0 <;> simp]
          exact P.one_loses hN (Stage.fits_side false (A t) (legal.1 t) e) one (says_inputs stamped a τ ⟨0, hN⟩).2 run (by rw [Subsingleton.elim 0 p]; exact hp t)
      obtain ⟨i, c⟩ := (A t).extend_out (legal.1 t) hN out
      exact ⟨_, i, _, c, trivial, rfl⟩
    obtain ⟨r', e'⟩ := g.run
    exact ⟨r', ⟨0, hN⟩, fun t => by rw [e']; exact e t (Nat.zero_le t)⟩

/-- **What a check with `d + 1` machines covers, exactly.** For every `d ≥ 2` and `n ≥ 1`: every legal algorithm that solves consensus with `d + 1` machines does so with `n`, if and only if `n` is 1 or at least `d`. -/
theorem covered_exactly (hd : 2 ≤ d) (stamped : Bool) (n : Nat) (hn : 0 < n) :
    (∀ A, LedLegal d stamped A → LedSolves d (d + 1) stamped A → LedSolves d n stamped A) ↔ n = 1 ∨ d ≤ n := by
  constructor
  · intro h
    obtain ⟨legal, large, small⟩ := small_exactly hd stamped
    refine Classical.byContradiction fun no => ?_
    exact (h _ legal (large _ (Nat.le_succ d))).1 (small n (by omega) (by omega))
  · rintro (rfl | le) A legal h
    · exact one_covered legal (Nat.succ_pos d) h
    · exact led_cutoff (by omega) legal h n hn (.inl le)

end Machines
