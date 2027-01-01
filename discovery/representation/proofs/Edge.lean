import discovery.representation.proofs.Residues

/- What the third bit resolves, conditioned on a common drift. -/
namespace Repair
open RingTest (Word Op sites drift wrap bounds Faithful)
open RingTest.Op
open Offset

variable {g : Int} {p q : Word}

private theorem far {i : Int} (hp : (p.length : Int) ≤ g+2) (mem : i ∈ sites p) :
    -g-1 ≤ 2*i-drift p ∧ 2*i-drift p ≤ g+1 := by
  have := List.length_pos_of_mem mem
  have := (bounds p).2.2 _ mem
  omega

private theorem few {i : Int} (hp : (p.length : Int) ≤ g+2)
    (mem : i ∈ sites p) (hi : outer g (drift p) i = true) :
    sites p = [i] ∨ ∃ j, (sites p = [i,j] ∨ sites p = [j,i]) ∧ 2*i-drift p = g := by
  have := (bounds p).2.2 _ mem
  simp only [outer, decide_eq_true_eq] at hi
  have len : (sites p).length ≤ 2 := by omega
  cases shape : sites p with
  | nil => simp [shape] at mem
  | cons a l =>
    cases l with
    | nil =>
      simp only [shape, List.mem_singleton] at mem
      exact .inl (by rw [mem])
    | cons b t =>
      rw [shape] at len
      have e : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at len; omega)
      subst t
      have size : (sites p).length = 2 := by simp [shape]
      simp only [shape, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inr ⟨b,.inl rfl,by omega⟩
      · exact .inr ⟨a,.inr rfl,by omega⟩

private theorem outside (hp : (p.length : Int) ≤ g+2)
    (yes : flag g p = true) :
    ∃ i ∈ sites p, outer g (drift p) i = true ∧
      (sites p = [i] ∨ ∃ j, (sites p = [i,j] ∨ sites p = [j,i]) ∧
        2*i-drift p = g ∧ j ≠ i) := by
  have some (l : List Int) (hit : parity (outer g (drift p)) l = true) :
      ∃ i ∈ l, outer g (drift p) i = true := by
    induction l with
    | nil => contradiction
    | cons x l ih =>
      cases e : outer g (drift p) x
      · obtain ⟨i,hi,a⟩ := ih (by simpa [parity,e] using hit)
        exact ⟨i,List.mem_cons_of_mem _ hi,a⟩
      · exact ⟨x,by simp,e⟩
  obtain ⟨i,mem,hit⟩ := some _ yes
  refine ⟨i,mem,hit,?_⟩
  rcases few hp mem hit with a | ⟨j,e,k⟩
  · exact .inl a
  refine .inr ⟨j,e,k,?_⟩
  rintro rfl
  rcases e with a | a <;> simp [flag, a, parity] at yes

private theorem cancel (a b x : Int) :
    RingTest.flip a b (RingTest.flip a b x) = x := by
  unfold RingTest.flip
  split <;> split <;> grind

private theorem plain (w : Word) :
    ∃ u : Word, drift u = drift w ∧ sites u = [] := by
  induction w with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons op w ih =>
    obtain ⟨u,hd,hs⟩ := ih
    cases op
    · exact ⟨L::u, by simp [drift, hd], by simp [sites, hs]⟩
    · exact ⟨R::u, by simp [drift, hd], by simp [sites, hs]⟩
    · exact ⟨u,hd,hs⟩

-- If the flag is clear, the only possible excursion outside the band
-- is a pair of exchanges at exactly the same address. It cancels.
private theorem inside (hp : (p.length : Int) ≤ g+2)
    (no : flag g p = false) :
    ∃ u : Word, drift u = drift p ∧ (∀ n, Agree g n p u) ∧
      ∀ i ∈ sites u, -g ≤ 2*i-drift p ∧ 2*i-drift p < g := by
  by_cases hit : ∃ i ∈ sites p, outer g (drift p) i = true
  · obtain ⟨i,mem,high⟩ := hit
    rcases few hp mem high with one | ⟨j,e,edge⟩
    · simp [flag, one, parity, high] at no
    have hj : j ∈ sites p := by rcases e with a | a <;> simp [a]
    have := (bounds p).2.2 j hj
    have two : (sites p).length = 2 := by rcases e with a | a <;> simp [a]
    have both : outer g (drift p) j = true := by
      rcases e with a | a <;> simpa [flag, a, parity, high] using no
    simp only [outer, decide_eq_true_eq] at both
    have same : j = i := by omega
    subst j
    obtain ⟨u,d,s⟩ := plain p
    refine ⟨u,d,?_,by simp [s]⟩
    intro n x
    rcases e with a | a <;> simp only [position, a, s, run, cancel, d]
  · refine ⟨p,rfl,fun _ _ => rfl,?_⟩
    intro i hi
    have neg : outer g (drift p) i ≠ true := fun e => hit ⟨i,hi,e⟩
    have : ¬ (g ≤ 2*i-drift p ∨ 2*i-drift p < -g) := fun hx => neg (decide_eq_true hx)
    omega

-- Either half-open band is enough. All touched addresses (including
-- their exchange partners) then span strictly less than 2g.
private theorem band {m b a : Int} (hg : 3 ≤ g) (hm : 2*g < m)
    (dp : drift p = a) (dq : drift q = a) (h : Agree g (2*g) p q)
    (u : ∀ i ∈ sites p, b ≤ 2*i-a ∧ 2*i-a < b+2*g)
    (v : ∀ i ∈ sites q, b ≤ 2*i-a ∧ 2*i-a < b+2*g) :
    Agree g m p q := by
  let P (x : Int) := b ≤ 2*x-a ∧ 2*x-a < b+4*g
  have inj (k : Int) (hk : 2*g ≤ k) : Faithful P k := by
    rintro x y ⟨_,_⟩ ⟨_,_⟩ eq
    exact close (by omega) (by omega) eq
  apply lift_eq (P := P) _ _ (inj _ (by omega)) (inj _ (by omega))
    (by omega) (dp.trans dq.symm) h
  · rintro x ⟨i,mem,hx⟩
    have := u i mem
    unfold P
    omega
  · rintro x ⟨j,mem,hx⟩
    have := v j mem
    unfold P
    omega

private theorem off_agree (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (hd : drift p = drift q)
    (h : Agree g (2*g) p q) (a : flag g p = false) (b : flag g q = false)
    {m : Int} (hm : 2*g < m) : Agree g m p q := by
  obtain ⟨u,du,eu,hu⟩ := inside hp a
  obtain ⟨v,dv,ev,hv⟩ := inside hq b
  have start : Agree g (2*g) u v :=
    fun x => (eu _ x).symm.trans ((h x).trans (ev _ x))
  have target := band (b := -g) hg hm du (dv.trans hd.symm) start
    (by intro i mem; have := hu i mem; omega)
    (by intro j mem; have := hv j mem; omega)
  exact fun x => (eu _ x).trans ((target x).trans (ev _ x).symm)

-- The two extreme sites are g apart. Visiting both spends every turn.
-- Their order is then determined by the sign of the final displacement.
theorem ordered (w : Word) {i j : Int} (e : sites w = [i,j]) :
    2*(i-j)+drift w ≤ (w.length : Int)-2 ∧
    2*(j-i)-drift w ≤ (w.length : Int)-2 := by
  induction w generalizing i j with
  | nil => simp [sites] at e
  | cons op w ih =>
    cases op
    · rw [sites] at e
      obtain ⟨u,l,d,a,f⟩ := List.map_eq_cons_iff.mp e
      obtain ⟨v,f,b⟩ := List.map_eq_singleton_iff.mp f
      subst l
      have := ih d
      rw [drift, List.length_cons]
      omega
    · rw [sites] at e
      obtain ⟨u,l,d,a,f⟩ := List.map_eq_cons_iff.mp e
      obtain ⟨v,f,b⟩ := List.map_eq_singleton_iff.mp f
      subst l
      have := ih d
      rw [drift, List.length_cons]
      omega
    · simp only [sites, List.cons.injEq] at e
      have t := (bounds w).2.2 j (by simp [e.2])
      rw [e.2, List.length_singleton] at t
      rw [drift, List.length_cons]
      omega

private def odd (g i : Int) (w : Word) : Bool :=
  parity (fun x => decide (x%g = i%g)) (sites w)

private theorem edge_case {i : Int} (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (high : 2*i-drift p = g)
    (shape : sites p = [i] ∨ ∃ j, (sites p = [i,j] ∨ sites p = [j,i]) ∧
      2*i-drift p = g ∧ j ≠ i) :
    (odd g i p = true → ∀ k ∈ sites p, 1-g ≤ 2*k-drift p ∧ 2*k-drift p < 1+g) ∧
    (odd g i p = false → sites p = [i,i-g] ∨ sites p = [i-g,i]) := by
  rcases shape with one | ⟨j,e,_,ne⟩
  · simp [odd, parity, one]
    omega
  have hj : j ∈ sites p := by rcases e with a | a <;> simp [a]
  have two : (sites p).length = 2 := by rcases e with a | a <;> simp [a]
  have := (bounds p).2.2 _ hj
  by_cases low : j = i-g
  · subst j
    rcases e with a | a <;> simp [odd, parity, a, Int.sub_emod_right]
  · have diff : j%g ≠ i%g := fun eq => ne (close (by omega) (by omega) eq)
    rcases e with a | a <;> simp [odd, parity, a, diff] <;> omega

private theorem on_agree (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (hd : drift p = drift q)
    (h : Agree g (2*g) p q) (a : flag g p = true) (b : flag g q = true)
    {m : Int} (hm : 2*g < m) : Agree g m p q := by
  obtain ⟨i,hi,bi,si⟩ := outside hp a
  obtain ⟨j,hj,bj,sj⟩ := outside hq b
  have fi := far hp hi
  have fj := far hq hj
  simp only [outer, decide_eq_true_eq] at bi bj
  have same : odd g i p = odd g i q :=
    residue_parity (by omega) hd h (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
  have equal_sites : sites p = sites q → Agree g m p q := by
    intro e x
    simp only [position, e, hd]
  by_cases edge : 2*i-drift p = g
  · have je : j = i := by omega
    subst j
    have sp := edge_case hg hp edge si
    have sq := edge_case hg hq (i := i) (by omega) sj
    cases val : odd g i p with
    | true =>
      apply band (a := drift p) (b := 1-g) hg hm rfl hd.symm h
      · intro k hk
        have := sp.1 val k hk
        omega
      · intro k hk
        have := sq.1 (same.symm.trans val) k hk
        omega
    | false =>
      apply equal_sites
      rcases sp.2 val with ep | ep <;> rcases sq.2 (same.symm.trans val) with eq | eq
      · rw [ep, eq]
      · have := ordered p ep
        have := ordered q eq
        omega
      · have := ordered p ep
        have := ordered q eq
        omega
      · rw [ep, eq]
  · rcases si with s | ⟨_,_,_,_⟩
    · rcases sj with t | ⟨_,_,_,_⟩
      · simp only [odd, s, t, parity, Bool.xor_false, decide_eq_decide] at same
        have eq := same.mp trivial
        have e : i = j := by
          by_cases lt : i < j
          · have e : j = i+g := close (n := g) (by omega) (by omega) (by rwa [Int.add_emod_right])
            omega
          by_cases gt : j < i
          · have e : j = i-g := close (n := g) (by omega) (by omega) (by rwa [Int.sub_emod_right])
            omega
          omega
        apply equal_sites
        rw [s, t, e]
      · omega
    · omega

-- A flagged high site has a far endpoint which the unflagged word
-- cannot touch. On a sufficiently large ring its movement is visible.
private theorem visible (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (hd : drift p = drift q)
    (a : flag g p = true) (b : flag g q = false)
    {m : Int} (hm : 2*g+2 ≤ m) (h : Agree g m p q) : False := by
  obtain ⟨i,mem,hit,shape⟩ := outside hp a
  obtain ⟨v,dv,ev,hv⟩ := inside hq b
  have fi := far hp mem
  simp only [outer, decide_eq_true_eq] at hit
  let z := if g ≤ 2*i-drift p then i+g else i
  have hz : (z = i+g ∧ g ≤ 2*i-drift p) ∨ (z = i ∧ 2*i-drift p < -g) := by
    unfold z
    split <;> omega
  have fixed : run g (wrap m) (sites v) (z%m) = z%m := by
    apply stays
    rintro y ⟨j, hj, hy⟩ eq
    have := hv _ hj
    unfold wrap at eq
    have := close (by omega) (by omega) eq
    omega
  have eq := unshift (by omega) (hd.trans dv.symm) (p := p) (q := v)
    (fun x => (h x).trans (ev _ x)) z
  rw [fixed] at eq
  have ne : i%m ≠ (i+g)%m := by
    intro e
    have := close (by omega) (by omega) e
    omega
  rcases shape with one | ⟨j, two, top, diff⟩
  · rcases hz with ⟨e,_⟩ | ⟨e,_⟩ <;>
      simp [one, e, run, RingTest.flip, wrap, ne, Ne.symm ne] at eq
  · have e : z = i+g := by omega
    have hj : j ∈ sites p := by rcases two with a | a <;> simp [a]
    have fj := far hp hj
    have out (y : Int) (hy : y = j ∨ y = j+g) : y%m ≠ (i+g)%m := by
      intro bad
      have := close (by omega) (by omega) bad
      omega
    have l := out j (.inl rfl)
    have r := out (j+g) (.inr rfl)
    rcases two with s | s
    · simp only [s, e, run, RingTest.flip, wrap, Ne.symm ne, if_false, if_true] at eq
      split at eq <;> first | contradiction | (split at eq <;> contradiction)
    · simp [s, e, run, RingTest.flip, wrap, ne, Ne.symm ne, Ne.symm l, Ne.symm r] at eq

theorem fixed_drift (hg : 3 ≤ g) (hp : (p.length : Int) ≤ g+2)
    (hq : (q.length : Int) ≤ g+2) (hd : drift p = drift q) (h : Agree g (2*g) p q) :
    bit p = bit q ↔ ∀ m, 2*g < m → Agree g m p q := by
  rw [flag_iff hg hp hq hd h]
  constructor
  · intro eq m hm
    cases val : flag g p
    · exact off_agree hg hp hq hd h val (eq.symm.trans val) hm
    · exact on_agree hg hp hq hd h val (eq.symm.trans val) hm
  · intro stable
    have hm := stable (2*g+2) (by omega)
    cases a : flag g p <;> cases b : flag g q
    · rfl
    · exact False.elim (visible hg hq hp hd.symm b a (by omega : 2*g+2 ≤ 2*g+2)
        (fun x => (hm x).symm))
    · exact False.elim (visible hg hp hq hd a b (by omega) hm)
    · rfl

#print axioms fixed_drift
end Repair
