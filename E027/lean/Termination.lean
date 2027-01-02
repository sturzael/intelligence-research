import Cutoff
import Rules
/-!
Termination on its own: `d + 1` machines are enough to check it if no round combines `min` and `all` (the paper's rule RT).
Without such a rule, `2d + 1` machines can be needed (`termination_alone_needs_more` in Examples.lean).

The idea: start with both values among the inputs and follow the votes through the rounds. They have one of three fates: everybody can have its own, all have the same, or they get lost.
* The fates can be read off the algorithm's text, and every run obeys them, with any number of machines.
* With more than `d` machines, some run does all that the text allows. For `n - 1` out of `n > d` machines are more than any share `k/d` below 1, so everybody may miss one vote of its choice.
So above `d` machines, their number makes no difference.
Lean 4.24.0, no Mathlib.
-/
namespace Machines

/-! ### Reading the text -/

/-- What the text says about the votes in a field. `own`: everybody has one, and it can be its own input. `one`: everybody has the same. `lost`: it can be that nobody has one. -/
inductive Fate | own | one | lost
  deriving DecidableEq

variable {n d : Nat} {w : Net} {G H : Guard} {a : Fin n → Bool} {x y i c : Fin n → Vote} {A : Nat → Phase} {b : Bool} {k : Fate}

/-- What one round does to the votes. They get lost if the network promises no number of machines, or if `all` meets both values. If all hear the same machines, `min` and `most` make them equal. -/
def Fate.after (w : Net) (G : Guard) (k : Fate) : Fate :=
  if w.hear = none ∨ (k = own ∧ G.pred = .all) then lost else if k = own ∧ w.same ∧ G.pred ≠ .any then one else k
/-- What a path does to the votes. -/
def Path.fate : Path → Fate → Fate
  | last w G, k => k.after w G
  | more w G rest, k => rest.fate (k.after w G)
/-- The fates of the new inputs and of the decisions. An end that is missing writes nothing. -/
def Phase.fate : Phase → Fate → Fate × Fate
  | stem w G rest, k => rest.fate (k.after w G)
  | fork w G H i c, k => (i.elim id Path.fate (k.after w G), c.elim id Path.fate (k.after w H))
  | apart i c, k => (i.elim (fun _ => .lost) Path.fate k, c.elim (fun _ => .lost) Path.fate k)
/-- The fate of the inputs of phase `t`. If the new ones get lost, the old ones stay. -/
def inputFate (A : Nat → Phase) : Nat → Fate
  | 0 => .own
  | t + 1 => let new := ((A t).fate (inputFate A t)).1; if new = .lost then inputFate A t else new
/-- **The text lets somebody wait for ever**: in every phase the decisions can get lost. -/
def Waits (A : Nat → Phase) : Prop := ∀ t, ((A t).fate (inputFate A t)).2 = .lost

/-! ### Every run obeys the text -/

/-- What a fate promises: nobody is blank unless votes are lost, and `one` means at most one value. -/
def Fate.Holds (k : Fate) (x : Fin n → Vote) : Prop := (k ≠ lost → Filled x) ∧ (k = one → Single x)

/-- If enough votes were heard, some value is allowed, but for `all` they must be equal. -/
theorem Guard.gives_some {h : Bool → Nat} (enough : G.need * n < d * (h false + h true)) (e : G.pred ≠ .all ∨ ∃ v, h v = 0) : ¬ G.gives d n h none := by
  have : h false + h true ≠ 0 := fun z => by simp [z] at enough
  cases p : G.pred <;> simp [gives, allows, p, enough] at e ⊢ <;> omega
/-- Only `any` can allow both values. -/
theorem Guard.not_both {h : Bool → Nat} (e : G.pred ≠ .any) (h0 : G.allows d n h false) (h1 : G.allows d n h true) : False := by
  have := h0.pos; have := h0.2; have := h1.2
  cases p : G.pred <;> simp [p] at * <;> omega

/-- Every round keeps the promise. -/
theorem round_holds (f : G.fits d b w) (h : k.Holds x) (r : round d n w G x y) : (k.after w G).Holds y := by
  obtain ⟨S, ok, g⟩ := r
  unfold Fate.after; split
  · exact ⟨(absurd rfl ·), nofun⟩
  next sure =>
  have ⟨sure, not_all⟩ := not_or.1 sure
  have fill (k0 : k ≠ .lost) : Filled y := fun p e => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 sure
    have := ok.1 c hc p
    rw [← heard_sum x (S p), count_zero.2 fun q => by rw [beq_eq_false_iff_ne.2 (h.1 k0 q), Bool.and_false], Nat.add_zero] at this
    refine Guard.gives_some (by rcases (f.2.2.2 c hc).2 with e | e <;> rw [e] <;> omega) ?_ (e ▸ g p)
    cases k with
    | lost => exact absurd rfl k0
    | one => exact .inr ((h.2 rfl).imp fun v hv => count_zero.2 (by simp [hv]))
    | own => exact .inl (by simpa using not_all)
  split
  next e =>
    refine ⟨fun _ => fill (by simp [e.1]), fun _ => (mixed_or_single y).resolve_left fun m => ?_⟩
    obtain ⟨p, hp⟩ := m false; obtain ⟨q, hq⟩ := m true
    exact Guard.not_both e.2.2 (by simpa [hp] using g p) (by simpa [hq, ok.2 e.2.1 p q] using g q)
  next => exact ⟨fill, fun e => (h.2 e).imp fun v hv p e => (round_values ⟨S, ok, g⟩ e).elim hv⟩
/-- Every path keeps it. -/
theorem Path.holds (P : Path) (f : P.fits d b) (h : k.Holds x) (r : P.run d n x y) : (P.fate k).Holds y := by
  induction P generalizing b k x with
  | last => exact round_holds f h r
  | more _ _ _ ih => obtain ⟨z, r, s⟩ := r; exact ih f.2 (round_holds f.1 h r) s
/-- Every phase keeps it at both ends. -/
theorem Phase.holds (P : Phase) (f : P.fits d b) (h : k.Holds x) (r : P.run d n x i c) : (P.fate k).1.Holds i ∧ (P.fate k).2.Holds c := by
  have gone {x : Fin n → Vote} : Fate.lost.Holds x := ⟨(absurd rfl ·), nofun⟩
  induction P generalizing b k x with
  | stem w G rest ih => obtain ⟨y, s, r⟩ := r; exact ih f.2 (round_holds f.1 h s) r
  | fork w G H i c =>
    obtain ⟨y, z, ⟨S, ok, g⟩, ri, rc⟩ := r
    have hy := round_holds f.1 h ⟨S, ok, fun p => (g p).1⟩
    have hz := round_holds f.2.1 h ⟨S, ok, fun p => (g p).2⟩
    constructor
    · cases i with | none => exact ri ▸ hy | some P => exact P.holds (f.2.2.1 P rfl) hy ri
    · cases c with | none => exact rc ▸ hz | some P => exact P.holds (f.2.2.2 P rfl) hz rc
  | apart i c =>
    constructor
    · cases i with | none => exact gone | some P => exact P.holds (f.1 P rfl) h r.1
    · cases c with | none => exact gone | some P => exact P.holds (f.2 P rfl) h r.2

/-- **If somebody waits for ever in a run of any size, the text allows it.** -/
theorem waits_of_hangs (legal : Legal d A) (h : Hangs d n A) : Waits A := by
  obtain ⟨r, p, hp⟩ := h
  have filled t : Filled (full (r.input t)) := fun _ => nofun
  have inputs t : inputFate A t = .one → Single (full (r.input t)) := by
    induction t with
    | zero => nofun
    | succ t ih =>
      obtain ⟨i, s, e⟩ := r.step t
      have new := ((A t).holds (legal.1 t) ⟨fun _ => filled t, ih⟩ s).1
      have keep {q v} (h : full (r.input (t + 1)) q = some v) : i q = some v ∨ i q = none ∧ full (r.input t) q = some v := by
        cases hi : i q <;> simpa [full, e q, hi] using h
      simp only [inputFate]; split
      next => exact fun one => (ih one).imp fun v hv q h => (keep h).elim (fun h => ((A t).values s (.inl h)).elim hv) fun h => hv q h.2
      next k => exact fun one => (new.2 one).imp fun v hv q h => (keep h).elim (hv q) fun h => new.1 k q h.1
  intro t
  obtain ⟨i, s, -⟩ := r.step t
  exact Classical.byContradiction fun e => ((A t).holds (legal.1 t) ⟨fun _ => filled t, inputs t⟩ s).2.1 e p (hp t)

/-! ### With more than `d` machines, some run does what the text allows -/

/-- The field that goes with a fate, for the inputs `a`. -/
def Fate.field (a : Fin n → Bool) : Fate → Fin n → Vote
  | own => full a
  | one => fun _ => some false
  | lost => fun _ => none
/-- Inputs on which one missed vote can turn the guard: a single 0 for `min`, and for `most` as many zeros as ones, or one less. -/
def Suits (a : Fin n → Bool) (G : Guard) : Prop := (G.pred = .min → num (full a) (some false) = 1) ∧ (G.pred = .most → num (full a) (some false) = n / 2)
/-- No round has `min` for one field and `all` for the other, unless the network promises no number of machines, or the same ones for all. -/
def Phase.tame : Phase → Prop
  | stem _ _ rest => rest.tame
  | fork w G H _ _ => w.hear ≠ none → w.same = false → ¬ (G.pred = .min ∧ H.pred = .all) ∧ ¬ (G.pred = .all ∧ H.pred = .min)
  | apart .. => True

/-- With more than `d` machines, all but one of them are enough for every share below 1. -/
theorem all_but_one (hn : d < n) {s m : Nat} (hs : s < d) (hm : n ≤ m + 1) : s * n < d * m := by
  have := Nat.mul_le_mul_right n hs; have := Nat.mul_le_mul_left d hm
  rw [Nat.succ_mul] at *; rw [Nat.mul_succ] at *; omega

/-- Among `f` zeros and `t` ones, a machine misses `s` votes against the value it wants, which is its own input, or 0 if all hear the same. Then it gets what the text says. -/
theorem Guard.gets (hn : d < n) (hG : G.need < d) (sure : w.hear ≠ none) {f t s : Nat} (sum : f + t = n) (s1 : s ≤ 1) (f0 : 0 < f) (t0 : s < t)
    (good : (G.pred = .min → f = 1 ∧ s = 1) ∧ (G.pred = .most → f = n / 2 ∧ s = 1) ∧ (G.pred = .all → w.same = true ∨ s < f)) (p : Fin n) {u : Bool} (hu : (!w.same && a p) = u) :
    G.gives d n (Tally.votes ⟨f - if u then s else 0, t - if u then 0 else s, 0⟩) ((Fate.own.after w G).field a p) := by
  have enough {m} (h : n ≤ m + 1) : G.need * n < d * m := all_but_one hn hG h
  cases e : G.pred <;> cases hs : w.same <;> cases hp : a p <;> simp [e, hs, hp] at good hu <;> subst hu <;>
    simp (discharger := omega) [gives, allows, Fate.after, Fate.field, full, *] <;> omega

/-- A round can do to both fields what the text says. -/
theorem round2_field (hn : d < n) (fG : G.fits d b w) (fH : H.fits d b w) (m : Mixed (full a)) (sG : b = true → Suits a G) (sH : b = true → Suits a H) (k : Fate)
    (tame : k = .own → w.hear ≠ none → w.same = false → ¬ (G.pred = .min ∧ H.pred = .all) ∧ ¬ (G.pred = .all ∧ H.pred = .min)) :
    round2 d n w G H (k.field a) ((k.after w G).field a) ((k.after w H).field a) := by
  have hn0 : 0 < n := by omega
  by_cases sure : w.hear = none
  · exact ⟨fun _ _ => false, ⟨by simp [sure], fun _ _ _ => rfl⟩, fun p => by simp [Fate.after, sure, Fate.field, Guard.gives, Guard.allows, heard, count]⟩
  cases k with
  | lost => exact ⟨_, fG.hear_all hn0, fun p => by simp [Fate.after, Fate.field, Guard.gives, Guard.allows, heard, count]⟩
  | one =>
    have get {K : Guard} (f : K.fits d b w) p : K.gives d n (heard (n := n) (fun _ => some false) fun _ => true) ((Fate.one.after w K).field a p) := by
      simpa [Fate.after, sure] using K.takes (num_zero.2 (by simp)) (f.enough hn0 (x := fun _ => some false) nofun)
    exact ⟨_, fG.hear_all hn0, fun p => ⟨get fG p, get fH p⟩⟩
  | own =>
    show round2 d n w G H (full a) _ _
    have sum := num_sum (full a); rw [num_full_none, Nat.add_zero] at sum
    have f0 := num_pos.2 (m false); have t0 := num_pos.2 (m true)
    -- With `min` or `most` in the round everybody misses one vote, otherwise none.
    obtain ⟨s, s1, t0, good⟩ : ∃ s, s ≤ 1 ∧ s < num (full a) (some true) ∧ ∀ K, K = G ∨ K = H →
        (K.pred = .min → num (full a) (some false) = 1 ∧ s = 1) ∧ (K.pred = .most → num (full a) (some false) = n / 2 ∧ s = 1) ∧ (K.pred = .all → w.same = true ∨ s < num (full a) (some false)) := by
      have := fG.most; have := fH.most; have ⟨_, _, _, _⟩ := fG; have ⟨_, _, _, _⟩ := fH
      unfold Suits at sG sH
      by_cases calm : (G.pred = .any ∨ G.pred = .all) ∧ (H.pred = .any ∨ H.pred = .all)
      · exact ⟨0, by grind⟩
      · exact ⟨1, by cases e : G.pred <;> cases e' : H.pred <;> grind⟩
    exact round2_iff.2 ⟨fun p => ⟨_ - if !w.same && a p then s else 0, _ - if !w.same && a p then 0 else s, 0⟩,
      fun p => ⟨Nat.sub_le .., Nat.sub_le .., Nat.zero_le _, fun c hc => all_but_one hn (fG.2.2.2 c hc).1 (by dsimp only; split <;> omega)⟩, fun h p q => by simp [h],
      fun p => ⟨Guard.gets hn fG.1 sure sum s1 f0 t0 (good G (.inl rfl)) p rfl, Guard.gets hn fH.1 sure sum s1 f0 t0 (good H (.inr rfl)) p rfl⟩⟩
/-- The same if it fills only one field. -/
theorem round_field (hn : d < n) (f : G.fits d b w) (m : Mixed (full a)) (s : b = true → Suits a G) (k : Fate) : round d n w G (k.field a) ((k.after w G).field a) :=
  round_iff.2 (round2_field hn f f m s s k (by simp +contextual))
/-- The same for a path. -/
theorem Path.field (hn : d < n) (m : Mixed (full a)) (P : Path) (f : P.fits d b) (suits : b = true → ∀ G ∈ P.guards, Suits a G) (k : Fate) : P.run d n (k.field a) ((P.fate k).field a) := by
  induction P generalizing b k with
  | last w G => exact round_field hn f m (suits · G (.head _)) k
  | more w G rest ih => exact ⟨_, round_field hn f.1 m (suits · G (.head _)) k, ih f.2 nofun _⟩
/-- The same for both ends of a phase. -/
theorem Phase.field (hn : d < n) (m : Mixed (full a)) (P : Phase) (f : P.fits d b) (suits : b = true → ∀ G ∈ P.guards, Suits a G) (tame : P.tame) (k : Fate) :
    P.run d n (k.field a) ((P.fate k).1.field a) ((P.fate k).2.field a) := by
  induction P generalizing b k with
  | stem w G rest ih => exact ⟨_, round_field hn f.1 m (suits · G (.head _)) k, ih f.2 nofun tame _⟩
  | fork w G H i c =>
    refine ⟨_, _, round2_field hn f.1 f.2.1 m (suits · G (.head _)) (suits · H (.tail _ (.head _))) k fun _ => tame, ?_, ?_⟩
    · cases i with | none => rfl | some P => exact P.field hn m (f.2.2.1 P rfl) nofun _
    · cases c with | none => rfl | some P => exact P.field hn m (f.2.2.2 P rfl) nofun _
  | apart i c =>
    constructor
    · cases i with | none => rfl | some P => exact P.field hn m (f.1 P rfl) (fun e G h => suits e G (by simp [guards, h])) k
    · cases c with | none => rfl | some P => exact P.field hn m (f.2 P rfl) (fun e G h => suits e G (by simp [guards, h])) k

/-- Some inputs suit all guards, because no algorithm has both `min` and `most` (R2). -/
theorem exists_suited (hd : 0 < d) (hn : d < n) (legal : Legal d A) : ∃ a : Fin n → Bool, Mixed (full a) ∧ ∀ t, ∀ G ∈ (A t).guards, Suits a G := by
  obtain ⟨z, z0, zn, h⟩ : ∃ z, 0 < z ∧ z < n ∧ ∀ t, ∀ G ∈ (A t).guards, (G.pred = .min → z = 1) ∧ (G.pred = .most → z = n / 2) := by
    by_cases most : ∃ t, ∃ G ∈ (A t).guards, G.pred = .most
    · obtain ⟨s, H, hH, e⟩ := most
      refine ⟨n / 2, by omega, by omega, fun t G hG => ⟨fun e' => ?_, fun _ => rfl⟩⟩
      rcases legal.2 s t H G hH hG with l | l <;> simpa [e, e'] using l.2
    · exact ⟨1, by omega, by omega, fun t G hG => ⟨fun _ => rfl, fun e => absurd ⟨t, G, hG, e⟩ most⟩⟩
  obtain ⟨a, -, ones⟩ := exists_sub (fun _ : Fin n => true) (n - z) (by rw [count_true]; omega)
  have ones : num (full a) (some true) = n - z := by simpa [num, full] using ones
  have sum := num_sum (full a); rw [num_full_none, ones] at sum
  have zeros : num (full a) (some false) = z := by omega
  exact ⟨a, fun v => num_pos.1 (by cases v <;> omega), fun t G hG => by rw [Suits, zeros]; exact h t G hG⟩
/-- **If the text allows it, somebody can wait for ever, with any number of machines above `d`.** In this run nobody ever decides. -/
theorem hangs_of_waits (hd : 0 < d) (legal : Legal d A) (tame : ∀ t, (A t).tame) (hn : d < n) (h : Waits A) : Hangs d n A := by
  obtain ⟨a, m, suits⟩ := exists_suited hd hn legal
  obtain ⟨r, -, h⟩ := Run.build (A := A) (d := d) (I := fun t b => full b = (inputFate A t).field a) (D := fun _ c => c = fun _ => none) (a := a) rfl fun t b hb => by
    refine ⟨_, _, hb ▸ (A t).field hn m (legal.1 t) (fun _ => suits t) (tame t) _, ?_, by rw [h t]; rfl⟩
    simp only [inputFate]
    cases ((A t).fate (inputFate A t)).1 <;> first | exact hb | rfl
  exact ⟨r, ⟨0, by omega⟩, fun t => by rw [h t]⟩

/-! ### The theorems -/

/-- The paper's rule RT is stricter than needed. -/
theorem Phase.noMinAll.tame {P : Phase} (h : P.noMinAll) : P.tame := by
  induction P with
  | stem _ _ _ ih => exact ih h
  | fork => exact fun _ _ => h
  | apart => trivial
/-- **Above `d` machines, whether somebody can wait for ever can be read off the text.** -/
theorem hangs_iff (hd : 0 < d) (legal : Legal d A) (tame : ∀ t, (A t).tame) (hn : d < n) : Hangs d n A ↔ Waits A := ⟨waits_of_hangs legal, hangs_of_waits hd legal tame hn⟩
/-- Above `d` machines, whether somebody can wait for ever does not depend on the number of machines. -/
theorem hangs_alike (hd : 0 < d) (legal : Legal d A) (tame : ∀ t, (A t).tame) (hn : d < n) : Hangs d n A ↔ Hangs d (d + 1) A :=
  (hangs_iff hd legal tame hn).trans (hangs_iff hd legal tame d.lt_succ_self).symm
/-- **Checking termination with `d + 1` machines is enough.** -/
theorem termination_cutoff (hd : 0 < d) (legal : Legal d A) (tame : ∀ t, (A t).tame) (h : Hangs d n A) : Hangs d (d + 1) A :=
  hangs_of_waits hd legal tame d.lt_succ_self (waits_of_hangs legal h)
end Machines
