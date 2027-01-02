import Heard
import Need
/-! What one machine can be made to write (`Can`), and chains of rounds (`Reach`). Lean 4.24.0, no Mathlib. -/
namespace Wide
variable {d n : Nat} {R : Rule} {x y : Fin n → Vote}

/-- How many machines hold `u`. -/
def num {n : Nat} (x : Fin n → Vote) (u : Vote) : Nat := count fun p => x p == u

/-- Hear `a` machines with `v`, `b` with `w` and `c` with nothing. -/
theorem pick_set {v w a b c : Nat} (ne : v ≠ w) (ha : a ≤ num x (some v)) (hb : b ≤ num x (some w)) (hc : c ≤ num x none) :
    ∃ S : Fin n → Bool, count S = a + b + c ∧ size x S = a + b ∧ times x S v = a ∧ times x S w = b ∧ ∀ u, hears x S u → (u = v ∧ 0 < a) ∨ (u = w ∧ 0 < b) := by
  obtain ⟨P, sp, cp⟩ := exists_sub _ _ ha; obtain ⟨Q, sq, cq⟩ := exists_sub _ _ hb; obtain ⟨T, st, ct⟩ := exists_sub _ _ hc
  have sp : ∀ q, P q = true → x q = some v := fun q h => by simpa using sp q h
  have sq : ∀ q, Q q = true → x q = some w := fun q h => by simpa using sq q h
  have st : ∀ q, T q = true → x q = none := fun q h => by simpa using st q h
  let S : Fin n → Bool := fun q => P q || Q q || T q
  have tv : times x S v = a := by
    rw [← cp]; refine count_congr fun q => ?_
    cases p : P q
    · cases h : Q q
      · cases t : T q
        · simp [S, p, h, t]
        · simp [st q t]
      · simp [sq q h, Ne.symm ne]
    · simp [S, p, sp q p]
  have tw : times x S w = b := by
    rw [← cq]; refine count_congr fun q => ?_
    cases h : Q q
    · cases p : P q
      · cases t : T q
        · simp [S, p, h, t]
        · simp [st q t]
      · simp [sp q p, ne]
    · simp [S, h, sq q h]
  have sz : size x S = a + b := by
    rw [size, count_split _ P, ← cp, ← cq]; congr 1
    · refine count_congr fun q => ?_
      cases p : P q <;> simp [S, p]; simp [sp q p]
    · refine count_congr fun q => ?_
      cases h : Q q
      · cases p : P q
        · cases t : T q
          · simp [S, p, h, t]
          · simp [st q t]
        · simp
      · cases p : P q
        · simp [S, h, sq q h]
        · exact absurd (Option.some.inj ((sp q p).symm.trans (sq q h))) ne
  refine ⟨S, ?_, sz, tv, tw, fun u ⟨q, hq, e⟩ => ?_⟩
  · rw [count_split S fun q => (x q).isSome]; 
    have : count (fun q => S q && (x q).isSome) = a + b := sz
    rw [this, ← ct]; congr 1; refine count_congr fun q => ?_
    cases t : T q
    · cases p : P q
      · cases h : Q q
        · simp [S, p, h, t]
        · simp [sq q h]
      · simp [sp q p]
    · simp [S, t, st q t]
  · simp only [S, Bool.or_eq_true] at hq
    rcases hq with (h | h) | h
    · have := sp q h; rw [e] at this; cases this; exact Or.inl ⟨rfl, by rw [← cp]; exact count_pos.2 ⟨q, h⟩⟩
    · have := sq q h; rw [e] at this; cases this; exact Or.inr ⟨rfl, by rw [← cq]; exact count_pos.2 ⟨q, h⟩⟩
    · rw [st q h] at e; cases e

/-- With a promise of level `l`, a machine can be made to write `u` when `x` is sent. -/
def Can (d : Nat) {n : Nat} (R : Rule) (l : Nat) (x : Fin n → Vote) (u : Vote) : Prop := ∃ S : Fin n → Bool, l ≤ slot d n (count S) ∧ R.gives d x S u

section
variable (hn : 0 < n) {v w a b c l : Nat} (ne : v ≠ w)
include hn ne
theorem can_one (ha : a ≤ num x (some v)) (hc : c ≤ num x none) (o : 1 ≤ R.one) (s : R.one ≤ slot d n a) (hl : l ≤ slot d n (a + c)) : Can d R l x (some v) := by
  obtain ⟨S, c1, c2, c3, _, c5⟩ := pick_set (b := 0) ne ha (Nat.zero_le _) hc
  have p := pos_of_slot hn (Nat.le_trans o s)
  refine ⟨S, by rw [c1]; exact hl, takes_one hn (times_pos.1 (by omega)) (fun u hu => ?_) o (by rw [c2]; exact s)⟩
  rcases c5 u hu with ⟨h, _⟩ | ⟨_, h⟩; exact h; omega
theorem can_none_one (ha : a ≤ num x (some v)) (hc : c ≤ num x none) (s : ¬ (1 ≤ R.one ∧ R.one ≤ slot d n a)) (hl : l ≤ slot d n (a + c)) : Can d R l x none := by
  obtain ⟨S, c1, c2, c3, _, c5⟩ := pick_set (b := 0) ne ha (Nat.zero_le _) hc
  refine ⟨S, by rw [c1]; exact hl, fun u t => ?_⟩
  rcases t with ⟨_, _, k⟩ | ⟨⟨z, z', hz, hz', e⟩, _⟩
  · exact s ((one_ok hn).1 (by rw [c2] at k; exact k))
  · rcases c5 z hz with ⟨h, _⟩ | ⟨_, h⟩
    · rcases c5 z' hz' with ⟨h', _⟩ | ⟨_, h'⟩
      · exact e (h.trans h'.symm)
      · omega
    · omega
theorem can_none_two (ha : a ≤ num x (some v)) (hb : b ≤ num x (some w)) (hc : c ≤ num x none) (pa : 1 ≤ a) (pb : 1 ≤ b) (s : R.line (slot d n (a + b)) = none)
    (hl : l ≤ slot d n (a + b + c)) : Can d R l x none := by
  obtain ⟨S, c1, c2, c3, c4, c5⟩ := pick_set ne ha hb hc
  refine ⟨S, by rw [c1]; exact hl, fun u t => ?_⟩
  rcases t with ⟨_, o, _⟩ | ⟨_, o, h, _⟩
  · exact ne ((o v (times_pos.1 (by omega))).trans (o w (times_pos.1 (by omega))).symm)
  · rw [pick_line hn, c2, s] at h; cases h
theorem can_two {o : Op} (ha : a ≤ num x (some v)) (hb : b ≤ num x (some w)) (pa : 1 ≤ a) (pb : 1 ≤ b) (s : R.line (slot d n (a + b)) = some o)
    (hl : l ≤ slot d n (a + b)) (h : match o with | .min => v < w | .smor => b < a ∨ (a = b ∧ v < w)) : Can d R l x (some v) := by
  obtain ⟨S, c1, c2, c3, c4, c5⟩ := pick_set (c := 0) ne ha hb (Nat.zero_le _)
  have hv : hears x S v := times_pos.1 (by omega)
  have hw : hears x S w := times_pos.1 (by omega)
  refine ⟨S, by rw [c1]; exact hl, Or.inr ⟨⟨v, w, hv, hw, ne⟩, o, by rw [pick_line hn, c2]; exact s, ?_⟩⟩
  cases o with
  | min => exact ⟨hv, fun u hu => by rcases c5 u hu with ⟨e, _⟩ | ⟨e, _⟩ <;> simp only at h <;> omega⟩
  | smor => exact ⟨hv, fun u hu => by
      rcases c5 u hu with ⟨e, _⟩ | ⟨e, _⟩
      · exact Or.inr (by rw [e]; exact ⟨rfl, Nat.le_refl _⟩)
      · rw [e, c3, c4]; simp only at h; omega⟩
end

/-! ### Chains of rounds -/
/-- One round can lead from field `x` to field `y`. -/
def Goes (d : Nat) {n : Nat} (R : Rule) (w : Net) (x y : Fin n → Vote) : Prop := ∃ S : Fin n → Fin n → Bool, w.ok d S ∧ ∀ p, R.gives d x (S p) (y p)
theorem goes_free (hn : 0 < n) {w : Net} (f : w.same = false) (h : ∀ p, Can d R w.lv x (y p)) : Goes d R w x y := by
  obtain ⟨S, hS⟩ := Classical.axiomOfChoice h
  exact ⟨S, (net_ok hn).2 ⟨fun p => (hS p).1, fun c => by rw [f] at c; cases c⟩, fun p => (hS p).2⟩
theorem goes_const (hn : 0 < n) {w : Net} {u : Vote} (h : Can d R w.lv x u) : Goes d R w x fun _ => u := by
  obtain ⟨S, a, b⟩ := h
  exact ⟨fun _ => S, (net_ok hn).2 ⟨fun _ => a, fun _ _ _ => rfl⟩, fun _ => b⟩

inductive Reach (d : Nat) {n : Nat} (A : Alg) (w : Nat → Net) (i : Nat) (x : Fin n → Vote) : Nat → (Fin n → Vote) → Prop
  | refl : Reach d A w i x i x
  | step {j y z} : Reach d A w i x j y → Goes d (A.rule j) (w j) y z → Reach d A w i x (j + 1) z
variable {A : Alg} {w : Nat → Net}
theorem Reach.trans {i j k : Nat} {z : Fin n → Vote} (a : Reach d A w i x j y) (b : Reach d A w j y k z) : Reach d A w i x k z := by
  induction b with | refl => exact a | step _ g ih => exact ih.step g
theorem Reach.one {i : Nat} (g : Goes d (A.rule i) (w i) x y) : Reach d A w i x (i + 1) y := Reach.refl.step g
theorem Reach.le {i j : Nat} (a : Reach d A w i x j y) : i ≤ j := by induction a with | refl => exact Nat.le_refl _ | step _ _ ih => exact Nat.le_succ_of_le ih
theorem Reach.fields {i j : Nat} (a : Reach d A w i x j y) : ∃ (z : Nat → Fin n → Vote) (S : Nat → Fin n → Fin n → Bool), z i = x ∧ z j = y ∧
    ∀ m, i ≤ m → m < j → (w m).ok d (S m) ∧ ∀ p, (A.rule m).gives d (z m) (S m p) (z (m + 1) p) := by
  induction a with
  | refl => exact ⟨fun _ => x, fun _ _ _ => true, rfl, rfl, fun m a b => by omega⟩
  | @step j y u r g ih =>
    obtain ⟨z, S, a, b, c⟩ := ih; obtain ⟨T, ok, gv⟩ := g; have ij := r.le
    refine ⟨fun m => if m = j + 1 then u else z m, fun m => if m = j then T else S m, by show (if i = j + 1 then u else z i) = x; rw [if_neg (by omega)]; exact a, if_pos rfl, fun m h1 h2 => ?_⟩
    by_cases e : m = j
    · subst e; simp only [if_true]; rw [if_neg (by omega), b]; exact ⟨ok, gv⟩
    · simp only [if_neg e]; rw [if_neg (show m ≠ j + 1 by omega), if_neg (show ¬ m + 1 = j + 1 by omega)]; exact c m h1 (by omega)

/-- One phase can lead from inputs `i` to inputs `i'` with decisions `o`. -/
def Phase (d : Nat) {n : Nat} (A : Alg) (w : Nat → Net) (i i' : Fin n → Nat) (o : Fin n → Vote) : Prop :=
  ∃ y, Reach d A w 0 (fun p => some (i p)) A.ir y ∧ Reach d A w A.ir y A.r o ∧ i' = fun p => (y p).getD (i p)

/-- Phases that can follow each other make a run. -/
theorem run_of (W : Nat → Nat → Net) (Q : Nat → (Fin n → Nat) → (Fin n → Nat) → (Fin n → Vote) → Prop)
    (h : ∀ t i, ∃ i' o, Phase d A (W t) i i' o ∧ Q t i i' o) (i0 : Fin n → Nat) :
    ∃ R : Run d n A, R.input 0 = i0 ∧ ∀ t, R.keeps (W t) t ∧ Q t (R.input t) (R.input (t + 1)) (R.field t A.r) := by
  have h' : ∀ q : Nat × (Fin n → Nat), ∃ c : (Fin n → Nat) × (Nat → Fin n → Vote) × (Nat → Fin n → Fin n → Bool),
      (c.2.1 0 = fun p => some (q.2 p)) ∧ (∀ m, m < A.r → (W q.1 m).ok d (c.2.2 m) ∧ ∀ p, (A.rule m).gives d (c.2.1 m) (c.2.2 m p) (c.2.1 (m + 1) p)) ∧
      (c.1 = fun p => (c.2.1 A.ir p).getD (q.2 p)) ∧ Q q.1 q.2 c.1 (c.2.1 A.r) := by
    rintro ⟨t, i⟩
    obtain ⟨i', o, ⟨y, r1, r2, e⟩, hQ⟩ := h t i
    obtain ⟨z, S, a, b, c⟩ := r1.fields; obtain ⟨z', S', a', b', c'⟩ := r2.fields
    have l := r2.le
    have za : ∀ m, m ≤ A.ir → (if m < A.ir then z m else z' m) = z m := fun m hm => by
      by_cases k : m < A.ir
      · rw [if_pos k]
      · rw [if_neg k, show m = A.ir by omega, b, a']
    have zb : ∀ m, A.ir ≤ m → (if m < A.ir then z m else z' m) = z' m := fun m hm => if_neg (by omega)
    refine ⟨⟨i', fun m => if m < A.ir then z m else z' m, fun m => if m < A.ir then S m else S' m⟩, ?_, fun m hm => ?_, ?_, ?_⟩
    · show (if 0 < A.ir then z 0 else z' 0) = _
      rw [za 0 (Nat.zero_le _), a]
    · by_cases k : m < A.ir
      · simp only [if_pos k]; rw [za (m + 1) k]; exact c m (Nat.zero_le _) k
      · simp only [if_neg k]; rw [zb (m + 1) (by omega)]; exact c' m (by omega) hm
    · simp only; rw [zb A.ir (Nat.le_refl _), a', e]
    · simp only; rw [zb A.r l, b']; exact hQ
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h'
  let inp : Nat → Fin n → Nat := fun t => Nat.rec i0 (fun t i => (f (t, i)).1) t
  refine ⟨⟨inp, fun t => (f (t, inp t)).2.1, fun t => (f (t, inp t)).2.2, fun t p => congrFun (hf (t, inp t)).1 p, fun t m p hm => ((hf (t, inp t)).2.1 m hm).2 p,
    fun t p => congrFun (hf (t, inp t)).2.2.1 p⟩, rfl, fun t => ⟨fun m hm => ((hf (t, inp t)).2.1 m hm).1, (hf (t, inp t)).2.2.2⟩⟩
end Wide
