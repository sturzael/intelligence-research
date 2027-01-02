import Engine
import Certs
/-!
# Routing three tokens

`route`: in a list of length `n ≥ 6`, any three entries `a, b, c` can be brought to the last three places, in this
order, in at most `n - 2` moves, unless the list starts with `c, b, a`; then `n - 1` moves suffice.
-/
namespace Cyc

/-! ## Length 6, by certificate -/

def t345 : PL := [some 3, some 4, some 5]
def t543 : PL := [some 5, some 4, some 3]

def gRoute (w : Nat) (q : PL) : Bool :=
  if q.take 3 == t543 then (run 5 w q).drop 3 == t345 else (run 4 w q).drop 3 == t345

theorem route6_check : (chk gRoute [5, 4, 3] (List.replicate 6 none) cRoute).isSome = true := by
  decide +kernel

theorem route6_nat (l : List Nat) (hl : l.length = 6) (h3 : 3 ∈ l) (h4 : 4 ∈ l) (h5 : 5 ∈ l) :
    ∃ w, (run 4 w l).drop 3 = [3, 4, 5] ∨ (l.take 3 = [5, 4, 3] ∧ (run 5 w l).drop 3 = [3, 4, 5]) := by
  obtain ⟨s', hs⟩ := Option.isSome_iff_exists.1 route6_check
  have hb := Fits.blanks l
  rw [hl] at hb
  obtain ⟨w, q, hg, hq⟩ := chk_sound _ _ _ _ _ hs l hb (by simp [h3, h4, h5])
  refine ⟨w, ?_⟩
  unfold gRoute at hg
  split at hg
  · rename_i ht
    have e1 := hq.take 3
    have e2 := (run_fits 5 w hq).drop 3
    rw [eq_of_beq ht] at e1; rw [eq_of_beq hg] at e2
    exact .inr ⟨Fits.all_known (m := [5, 4, 3]) e1, Fits.all_known (m := [3, 4, 5]) e2⟩
  · have e2 := (run_fits 4 w hq).drop 3
    rw [eq_of_beq hg] at e2
    exact .inl (Fits.all_known (m := [3, 4, 5]) e2)

theorem map_rotAt (f : Nat → Nat) (r : Bool) (i : Nat) (l : List Nat) :
    (rotAt r i l).map f = rotAt r i (l.map f) := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] | [_] | [_, _] | [_, _, _] => rfl
    | a :: b :: c :: d :: v => cases r <;> rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons x l => simp only [rotAt, List.map_cons, ih]

theorem map_run (f : Nat → Nat) (k w : Nat) (l : List Nat) : (run k w l).map f = run k w (l.map f) := by
  induction k generalizing w l with
  | zero => rfl
  | succ k ih =>
    unfold run
    split
    · rfl
    · rw [ih, map_rotAt]

/-- The three tokens can be brought to the end, in order, in at most `k` moves. -/
def ToEnd (k : Nat) (l : List Nat) (a b c : Nat) : Prop := ∃ l', Within k l (l' ++ [a, b, c])

theorem ToEnd.mono {j k : Nat} {l : List Nat} {a b c : Nat} (h : ToEnd j l a b c) (hjk : j ≤ k) :
    ToEnd k l a b c := let ⟨l', h⟩ := h; ⟨l', h.mono hjk⟩

/-- Relabelling of the three tokens. -/
def lab (a b c x : Nat) : Nat := if x = a then 3 else if x = b then 4 else if x = c then 5 else 0

theorem lab_three {a b c : Nat} {x y z : Nat}
    (h : [x, y, z].map (lab a b c) = [3, 4, 5]) : [x, y, z] = [a, b, c] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h ⊢
  unfold lab at h
  refine ⟨?_, ?_, ?_⟩
  · have := h.1; (repeat' split at this) <;> omega
  · have := h.2.1; (repeat' split at this) <;> omega
  · have := h.2.2; (repeat' split at this) <;> omega

theorem lab_list {a b c : Nat} {l : List Nat} (h : l.map (lab a b c) = [3, 4, 5]) : l = [a, b, c] := by
  have hl : l.length = 3 := by simpa using congrArg List.length h
  match l, hl with
  | [x, y, z], _ => exact lab_three h

theorem route6 (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (l : List Nat) (hl : l.length = 6)
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) :
    ToEnd 4 l a b c ∨ ∃ r, l = c :: b :: a :: r ∧ ToEnd 5 l a b c := by
  have la : lab a b c a = 3 := by simp [lab]
  have lb : lab a b c b = 4 := by simp [lab, Ne.symm hab]
  have lc : lab a b c c = 5 := by simp [lab, Ne.symm hac, Ne.symm hbc]
  have fin : ∀ k w, (run k w (l.map (lab a b c))).drop 3 = [3, 4, 5] → ToEnd k l a b c := by
    intro k w h
    rw [← map_run, ← List.map_drop] at h
    refine ⟨(run k w l).take 3, ?_⟩
    rw [← lab_list h, List.take_append_drop]
    exact run_within k w l
  obtain ⟨w, h | ⟨h1, h2⟩⟩ := route6_nat (l.map (lab a b c)) (by simpa using hl)
    (la ▸ List.mem_map_of_mem ha) (lb ▸ List.mem_map_of_mem hb) (lc ▸ List.mem_map_of_mem hc)
  · exact .inl (fin 4 w h)
  · refine .inr ?_
    match l, hl with
    | x :: y :: z :: r, _ =>
      have h3 : [z, y, x].map (lab a b c) = [3, 4, 5] := by
        simp only [List.map_cons, List.take, List.map_nil, List.cons.injEq, and_true] at h1 ⊢
        omega
      have := lab_three h3
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      exact ⟨r, rfl, fin 5 w h2⟩

/-! ## Induction on the length -/

/-- The hard case: one token `P` is first, one token `Q` is last, and the third one `R` lies between them. -/
theorem ends_case (a b c P Q R m : Nat) (mid : List Nat) (hm : mid.length = m + 5) (hR : R ∈ mid)
    (hQP : Q ≠ P) (hQ : Q ∉ mid)
    (ih : ∀ l : List Nat, l.length = m + 6 → P ∈ l → Q ∈ l → R ∈ l →
      ToEnd (m + 4) l a b c ∨ ∃ x y z r, l = x :: y :: z :: r ∧ Q ∈ [x, y, z]) :
    ToEnd (m + 5) (P :: mid ++ [Q]) a b c := by
  match mid, hm with
  | p :: q :: r :: s :: mid', hm =>
    have cons : ∀ x l, ToEnd (m + 4) l a b c → Within 1 (P :: (p :: q :: r :: s :: mid') ++ [Q]) (x :: l) →
        ToEnd (m + 5) (P :: (p :: q :: r :: s :: mid') ++ [Q]) a b c := by
      intro x l ⟨l', h⟩ h1
      refine ⟨x :: l', ?_⟩
      have := h1.trans (by simpa using h.append [x] [])
      exact this.mono (by omega)
    simp only [List.mem_cons, not_or] at hQ
    by_cases hp : R = p
    · -- rotate right: `P p q r ↦ r P p q`
      subst hp
      have h1 := ih (P :: R :: q :: s :: mid' ++ [Q]) (by simp at hm ⊢; omega) (by simp) (by simp) (by simp)
      refine cons r _ ?_ (Within.one (Move.right [] (s :: mid' ++ [Q]) P R q r))
      rcases h1 with h1 | ⟨x, y, z, t, e, hx⟩
      · exact h1
      · simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl, rfl, _⟩ := e
        simp [hQP, hQ] at hx
    · -- rotate left: `P p q r ↦ p q r P`
      have h1 := ih (q :: r :: P :: s :: mid' ++ [Q]) (by simp at hm ⊢; omega) (by simp) (by simp) (by
        simp only [List.mem_cons, hp, false_or] at hR
        simp only [List.cons_append, List.mem_cons, List.mem_append]
        rcases hR with h | h | h | h <;> simp [h])
      refine cons p _ ?_ (Within.one (Move.left [] (s :: mid' ++ [Q]) P p q r))
      rcases h1 with h1 | ⟨x, y, z, t, e, hx⟩
      · exact h1
      · simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl, rfl, _⟩ := e
        simp [hQP, hQ] at hx

theorem exists_snoc (l : List Nat) (h : l ≠ []) : ∃ t y, l = t ++ [y] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_concat_getLast h).symm⟩

theorem route (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ∀ (m : Nat) (l : List Nat),
    l.length = m + 6 → a ∈ l → b ∈ l → c ∈ l →
    ToEnd (m + 4) l a b c ∨ ∃ r, l = c :: b :: a :: r ∧ ToEnd (m + 5) l a b c := by
  intro m
  induction m with
  | zero => exact route6 a b c hab hac hbc
  | succ m ih =>
    intro l hl ha hb hc
    obtain ⟨x, t, rfl⟩ : ∃ x t, l = x :: t := by
      cases l with
      | nil => simp at hl
      | cons x t => exact ⟨x, t, rfl⟩
    have ht : t.length = m + 6 := by simpa using hl
    by_cases h1 : a ∈ t ∧ b ∈ t ∧ c ∈ t
    · -- the first place holds no token
      left
      have : ToEnd (m + 5) t a b c := by
        rcases ih t ht h1.1 h1.2.1 h1.2.2 with h | ⟨_, _, h⟩
        · exact h.mono (by omega)
        · exact h
      obtain ⟨l', h⟩ := this
      exact ⟨x :: l', by simpa using h.append [x] []⟩
    obtain ⟨mid, y, rfl⟩ := exists_snoc t (by intro h; simp [h] at ht)
    have hmid : mid.length = m + 5 := by simpa using ht
    by_cases h2 : a ∈ x :: mid ∧ b ∈ x :: mid ∧ c ∈ x :: mid
    · -- the last place holds no token
      have shift : ∀ k, ToEnd k (x :: mid) a b c → ToEnd (k + 1) (x :: (mid ++ [y])) a b c := by
        intro k ⟨l', h⟩
        refine ⟨l' ++ [y], ?_⟩
        have e1 := h.append [] [y]
        have e2 := Within.one (Move.right l' [] a b c y)
        simp only [List.nil_append, List.append_assoc, List.cons_append] at e1 e2 ⊢
        exact e1.trans e2
      rcases ih (x :: mid) (by simpa using hmid) h2.1 h2.2.1 h2.2.2 with h | ⟨r, e, h⟩
      · exact .inl (shift _ h)
      · refine .inr ⟨r ++ [y], ?_, shift _ h⟩
        rw [← List.cons_append, e]; simp
    · -- tokens at both ends
      left
      have ih' : ∀ Q, Q ∈ [c, b, a] → ∀ l : List Nat, l.length = m + 6 → a ∈ l → b ∈ l → c ∈ l →
          ToEnd (m + 4) l a b c ∨ ∃ x y z r, l = x :: y :: z :: r ∧ Q ∈ [x, y, z] := by
        intro Q hQ l hl ha hb hc
        rcases ih l hl ha hb hc with h | ⟨r, e, _⟩
        · exact .inl h
        · exact .inr ⟨c, b, a, r, e, hQ⟩
      have key : ∀ P Q R, P ∈ x :: (mid ++ [y]) → Q ∈ x :: (mid ++ [y]) → R ∈ x :: (mid ++ [y]) →
          P ∉ mid ++ [y] → Q ∉ x :: mid → Q ≠ P → R ≠ P → R ≠ Q →
          (∀ l : List Nat, l.length = m + 6 → P ∈ l → Q ∈ l → R ∈ l →
            ToEnd (m + 4) l a b c ∨ ∃ x y z r, l = x :: y :: z :: r ∧ Q ∈ [x, y, z]) →
          ToEnd (m + 5) (x :: (mid ++ [y])) a b c := by
        intro P Q R hP hQ hR nP nQ hQP hRP hRQ H
        have e1 : P = x := by
          rcases List.mem_cons.1 hP with h | h
          · exact h
          · exact absurd h nP
        have e2 : Q = y := by
          rw [← List.cons_append] at hQ
          rcases List.mem_append.1 hQ with h | h
          · exact absurd h nQ
          · simpa using h
        subst e1; subst e2
        have hR' : R ∈ mid := by simpa [hRP, hRQ] using hR
        exact ends_case a b c P Q R m mid hmid hR' hQP (fun h => nQ (by simp [h])) H
      have h1' : a ∉ mid ++ [y] ∨ b ∉ mid ++ [y] ∨ c ∉ mid ++ [y] := by
        by_cases p : a ∈ mid ++ [y]
        · by_cases q : b ∈ mid ++ [y]
          · exact .inr (.inr fun r => h1 ⟨p, q, r⟩)
          · exact .inr (.inl q)
        · exact .inl p
      have h2' : a ∉ x :: mid ∨ b ∉ x :: mid ∨ c ∉ x :: mid := by
        by_cases p : a ∈ x :: mid
        · by_cases q : b ∈ x :: mid
          · exact .inr (.inr fun r => h2 ⟨p, q, r⟩)
          · exact .inr (.inl q)
        · exact .inl p
      -- a token missing from both parts would be nowhere
      have no : ∀ T, T ∈ x :: (mid ++ [y]) → T ∉ mid ++ [y] → T ∉ x :: mid → False := by
        intro T hT n1 n2
        rcases List.mem_cons.1 hT with h | h
        · exact n2 (by simp [h])
        · exact n1 h
      rcases h1' with n1 | n1 | n1 <;> rcases h2' with n2 | n2 | n2
      · exact (no a ha n1 n2).elim
      · exact key a b c ha hb hc n1 n2 hab.symm hac.symm hbc.symm
          (fun l hl p q r => ih' b (by simp) l hl p q r)
      · exact key a c b ha hc hb n1 n2 hac.symm hab.symm hbc
          (fun l hl p q r => ih' c (by simp) l hl p r q)
      · exact key b a c hb ha hc n1 n2 hab hbc.symm hac.symm
          (fun l hl p q r => ih' a (by simp) l hl q p r)
      · exact (no b hb n1 n2).elim
      · exact key b c a hb hc ha n1 n2 hbc.symm hab hac
          (fun l hl p q r => ih' c (by simp) l hl r p q)
      · exact key c a b hc ha hb n1 n2 hac hbc hab.symm
          (fun l hl p q r => ih' a (by simp) l hl q r p)
      · exact key c b a hc hb ha n1 n2 hbc hac hab
          (fun l hl p q r => ih' b (by simp) l hl r q p)
      · exact (no c hc n1 n2).elim

end Cyc
