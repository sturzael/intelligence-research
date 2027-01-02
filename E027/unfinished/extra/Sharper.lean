import Termination
import Examples
/-!
The theorems of Termination.lean under a weaker condition. Only one kind of round can make termination harder to check:
it fills the inputs by `min` and from the same messages some votes by `all`, and these votes go through further rounds before anybody decides. The counterexample `cycle` has such a round.
So `all` for the inputs with `min` for the votes does no harm, and neither does `min` for the inputs with an `all` that decides at once.
Lean 4.24.0, no Mathlib.
-/
namespace Machines
variable {n d : Nat} {w : Net} {G H : Guard} {a u : Fin n → Bool} {x y z : Fin n → Vote} {A : Nat → Phase} {b : Bool}

/-- No round has `min` for the inputs and `all` for votes of further rounds, unless the network promises no number of machines, or the same ones for all. -/
def Phase.mild : Phase → Prop
  | stem _ _ rest => rest.mild
  | fork w G H _ c => w.hear ≠ none → w.same = false → G.pred = .min → H.pred = .all → c = none
  | apart .. => True
/-- This asks for less than `tame`. -/
theorem Phase.tame.mild {P : Phase} (h : P.tame) : P.mild := by
  induction P with
  | stem _ _ _ ih => exact ih h
  | fork => exact fun s f e e' => absurd ⟨e, e'⟩ (h s f).1
  | apart => trivial
/-- After the first round of a phase there is no `min` (R3). -/
theorem Phase.fits.tame {P : Phase} (f : P.fits d false) : P.tame := by
  induction P with
  | stem _ _ _ ih => exact ih f.2
  | fork => exact fun _ _ => ⟨fun h => (nomatch f.1.2.2.1 (.inl h.1)), fun h => (nomatch f.2.1.2.2.1 (.inl h.2))⟩
  | apart => trivial

/-- Who is in `u` votes 1, the others have no vote. -/
def ones (u : Fin n → Bool) : Fin n → Vote := fun p => if u p then some true else none

/-- **The round in question.** Only one machine sends 0, and everybody can choose whether to miss it. Who misses it gets 1 by `min` and by `all`. Who hears it gets 0 by `min` and nothing by `all`. -/
theorem round2_lone (hn : d < n) (fG : G.fits d b w) (fH : H.fits d b w) (free : w.same = false) (m : Mixed (full a)) (zero : num (full a) (some false) = 1)
    (hy : G.pred = .min ∧ y = full u ∨ G.pred = .all ∧ y = ones u) (hz : H.pred = .min ∧ z = full u ∨ H.pred = .all ∧ z = ones u) : round2 d n w G H (full a) y z := by
  have sum := num_sum (full a); rw [num_full_none, zero] at sum; have := num_pos.2 (m true)
  have get {K : Guard} {v : Fin n → Vote} (f : K.fits d b w) (h : K.pred = .min ∧ v = full u ∨ K.pred = .all ∧ v = ones u) p : K.gives d n (Tally.votes ⟨if u p then 0 else 1, n - 1, 0⟩) (v p) := by
    have enough {m} (h : n ≤ m + 1) : K.need * n < d * m := all_but_one hn f.1 h
    rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> cases h : u p <;> simp (discharger := omega) [Guard.gives, Guard.allows, full, ones, h, e, enough] <;> omega
  exact round2_iff.2 ⟨_, fun p => ⟨by dsimp only; split <;> omega, by dsimp only; omega, Nat.zero_le _, fun c hc => all_but_one hn (fG.2.2.2 c hc).1 (by dsimp only; omega)⟩,
    fun h => by simp [free] at h, fun p => ⟨get fG hy p, get fH hz p⟩⟩

/-- If at most one machine has a vote, everybody can miss it. -/
theorem Path.skip (hn : d < n) (P : Path) (f : P.fits d b) (few : n ≤ num x none + 1) : P.run d n x fun _ => none := by
  have first {w G b} (f : G.fits d b w) : round d n w G x fun _ => none := round_iff.2 (round2_iff.2 ⟨fun _ => ⟨0, 0, num x none⟩,
    fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, fun c hc => by simpa using all_but_one hn (f.2.2.2 c hc).1 few⟩, fun _ _ _ => rfl, fun _ => by simp [Guard.gives, Guard.allows]⟩)
  cases P with
  | last => exact first f
  | more _ _ rest => exact ⟨_, first f.1, rest.blank f.2 (by omega)⟩
/-- What is lost stays lost. -/
theorem Path.fate_lost (P : Path) : P.fate .lost = .lost := by
  induction P with
  | last => simp [fate, Fate.after]
  | more _ _ _ ih => simpa [fate, Fate.after] using ih
/-- What follows a fork can do what the text says, from any mixed votes. -/
theorem tail_field (hn : d < n) (m : Mixed (full a)) {o : Option Path} (f : ∀ P, o = some P → P.fits d false) (k : Fate) : tail d n o (k.field a) ((o.elim id Path.fate k).field a) :=
  match o, f with
  | none, _ => rfl
  | some P, f => P.field hn m (f P rfl) nofun k

/-- If the decisions can get lost, a machine `p` with input 0 can stay undecided, and the inputs do what the text says. -/
theorem Phase.stays (hn : d < n) (m : Mixed (full a)) {p : Fin n} (hp : a p = false) (P : Phase) (f : P.fits d true) (suits : ∀ G ∈ P.guards, Suits a G) (mild : P.mild) (k : Fate) (lost : (P.fate k).2 = .lost) :
    ∃ i c, P.run d n (k.field a) i c ∧ (i = (P.fate k).1.field a ∨ (P.fate k).1 = .lost ∧ k = .own ∧ ∀ q v, i q = some v → v = a q) ∧ c p = none := by
  cases P with
  | stem w G rest => exact ⟨_, _, Phase.field hn m _ f (fun _ => suits) (show rest.tame from Phase.fits.tame f.2) k, .inl rfl, by rw [lost]; rfl⟩
  | apart i c => exact ⟨_, _, Phase.field hn m _ f (fun _ => suits) trivial k, .inl rfl, by rw [lost]; rfl⟩
  | fork w G H i c =>
    have sG := suits G (.head _); have sH := suits H (.tail _ (.head _))
    by_cases odd : k = .own ∧ w.hear ≠ none ∧ w.same = false ∧ (G.pred = .min ∧ H.pred = .all ∨ G.pred = .all ∧ H.pred = .min)
    · obtain ⟨rfl, sure, free, odd⟩ := odd
      have zero : num (full a) (some false) = 1 := odd.elim (fun e => sG.1 e.1) fun e => sH.1 e.2
      have after K : Fate.own.after w K = if K.pred = .all then .lost else .own := by simp [Fate.after, sure, free]
      simp only [fate, after] at lost ⊢
      rcases odd with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [e, e', reduceCtorEq, if_true, if_false] at lost ⊢
      · -- Everybody gets its own input again. Only the machines with input 1 decide.
        cases mild sure free e e'
        exact ⟨_, _, ⟨_, _, round2_lone hn f.1 f.2.1 free m zero (.inl ⟨e, rfl⟩) (.inr ⟨e', rfl⟩), tail_field hn m f.2.2.1 .own, rfl⟩, .inl rfl, by simp [ones, hp]⟩
      · -- One machine with input 1 misses the 0. It writes 1, which it has already, and votes 1. The others vote 0. If a round follows on the input side, everybody misses what was written.
        obtain ⟨u, ua, u1⟩ := exists_sub a 1 (by simpa [num, full] using num_pos.2 (m true))
        have mu : Mixed (full u) := fun
          | false => ⟨p, by cases h : u p with | false => simp [full, h] | true => simp [ua p h] at hp⟩
          | true => (count_pos.1 (u1 ▸ Nat.one_pos)).imp fun q h => by simp [full, h]
        have few : n ≤ num (ones u) none + 1 := by
          have := count_not u
          rw [num, count_congr (Q := fun q => !u q) fun q => by cases h : u q <;> simp [ones, h]]; omega
        refine ⟨i.elim (ones u) fun _ _ => none, _, ⟨_, _, round2_lone hn f.1 f.2.1 free m zero (.inr ⟨e, rfl⟩) (.inl ⟨e', rfl⟩), ?_, tail_field hn mu f.2.2.2 .own⟩, .inr ⟨?_, trivial, ?_⟩, by rw [lost]; rfl⟩
        · cases i with | none => rfl | some P => exact P.skip hn (f.2.2.1 P rfl) few
        · cases i with | none => rfl | some P => exact P.fate_lost
        · cases i with | none => exact fun q v h => by cases e : u q <;> simp_all [ones] | some P => nofun
    · exact ⟨_, _, ⟨_, _, round2_field hn f.1 f.2.1 m (fun _ => sG) (fun _ => sH) k (by grind), tail_field hn m f.2.2.1 _, tail_field hn m f.2.2.2 _⟩, .inl rfl, by rw [show c.elim id Path.fate (k.after w H) = .lost from lost]; rfl⟩

/-- `hangs_of_waits` under the weaker condition. -/
theorem mild_hangs (hd : 0 < d) (legal : Legal d A) (mild : ∀ t, (A t).mild) (hn : d < n) (h : Waits A) : Hangs d n A := by
  obtain ⟨a, m, suits⟩ := exists_suited hd hn legal
  obtain ⟨p, hp⟩ := m false
  obtain ⟨r, -, h⟩ := Run.build (A := A) (d := d) (I := fun t b => full b = (inputFate A t).field a) (D := fun _ c => c p = none) (a := a) rfl fun t b hb => by
    obtain ⟨i, c, s, keep, hc⟩ := (A t).stays hn m (Option.some.inj hp) (legal.1 t) (suits t) (mild t) (inputFate A t) (h t)
    refine ⟨i, c, hb ▸ s, ?_, hc⟩
    simp only [inputFate]
    rcases keep with rfl | ⟨e, own, keep⟩
    · cases ((A t).fate (inputFate A t)).1 <;> first | exact hb | rfl
    · simp only [own] at hb
      cases (funext fun q => Option.some.inj (congrFun hb q) : b = a)
      rw [e, own]
      exact congrArg full (funext fun q => by cases h : i q with | none => simp [next, h] | some v => simp [next, h, keep q v h])
  exact ⟨r, p, h⟩
/-- Above `d` machines, whether somebody can wait for ever can be read off the text. -/
theorem mild_hangs_iff (hd : 0 < d) (legal : Legal d A) (mild : ∀ t, (A t).mild) (hn : d < n) : Hangs d n A ↔ Waits A := ⟨waits_of_hangs legal, mild_hangs hd legal mild hn⟩
/-- **Without that kind of round, checking termination with `d + 1` machines is enough.** -/
theorem mild_termination_cutoff (hd : 0 < d) (legal : Legal d A) (mild : ∀ t, (A t).mild) (h : Hangs d n A) : Hangs d (d + 1) A :=
  mild_hangs hd legal mild d.lt_succ_self (waits_of_hangs legal h)
/-- The counterexample has that kind of round. -/
theorem cycle_not_mild (d : Nat) : ¬ (cycle d 0).mild := by simp [cycle, thin, Phase.mild]
end Machines
