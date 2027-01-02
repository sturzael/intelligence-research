import discovery.representation.proofs.LocalGate

/- A counterexample to dropping the length bound in all three tests.
   Even agreeing at 2g and at every size from 2g+2 on can miss 2g+1. -/
namespace LocalGate.Boundary
open RingTest (Word sites drift wrap)
open RingTest.Op

-- Go out, exchange, and come back. Place the other exchange before
-- this excursion in one program and after it in the other.
def excursion (k : Nat) (t : Word) :=
  List.replicate k L ++ (S :: (List.replicate k R ++ t))

def first (g : Nat) : Word := S :: excursion (g+1) []
def last (g : Nat) : Word := excursion (g+1) [S]

private theorem outward (k : Nat) (t : Word) :
    drift (List.replicate k L ++ t) = drift t + (k : Int) ∧
    sites (List.replicate k L ++ t) = (sites t).map (· + (k : Int)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, drift, sites, ih.1, ih.2,
      List.map_map, Function.comp_def]
    refine ⟨by omega, ?_⟩
    congr 1
    funext i
    omega

private theorem back (k : Nat) (t : Word) :
    drift (List.replicate k R ++ t) = drift t - (k : Int) ∧
    sites (List.replicate k R ++ t) = (sites t).map (· - (k : Int)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, drift, sites, ih.1, ih.2,
      List.map_map, Function.comp_def]
    refine ⟨by omega, ?_⟩
    congr 1
    funext i
    omega

private theorem shape (g : Nat) :
    drift (first g) = 0 ∧ drift (last g) = 0 ∧
    tape [(0,(g : Int))] (first g) = [(0,(g : Int)),((g : Int)+1,2*(g : Int)+1)] ∧
    tape [(0,(g : Int))] (last g) = [((g : Int)+1,2*(g : Int)+1),(0,(g : Int))] := by
  simp only [first,last,tape,excursion,(outward _ _).1,(outward _ _).2,
    (back _ _).1,(back _ _).2,drift,sites]
  simp [translate]
  <;> omega

private theorem commute (a b c d x : Int) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) :
    RingTest.flip c d (RingTest.flip a b x) = RingTest.flip a b (RingTest.flip c d x) := by
  unfold RingTest.flip
  grind

theorem missed_size (g : Nat) (hg : 2 ≤ g) :
    (first g).length = 2*g+4 ∧ (last g).length = 2*g+4 ∧
    drift (first g) = drift (last g) ∧
    (∀ x, run id (tape [(0,(g : Int))] (first g)) x = run id (tape [(0,(g : Int))] (last g)) x) ∧
    Agree [(0,(g : Int))] (2*(g : Int)) (first g) (last g) ∧
    ¬ Agree [(0,(g : Int))] (2*(g : Int)+1) (first g) (last g) ∧
    (∀ n : Int, 2*g+2 ≤ n → Agree [(0,(g : Int))] n (first g) (last g)) := by
  obtain ⟨a,b,c,d⟩ := shape g
  have small (n : Int) (hn : 2*g ≤ n) :
      (g : Int)%n = g ∧ ((g : Int)+1)%n = g+1 := by
    exact ⟨Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)⟩
  refine ⟨by simp [first,excursion]; omega,by simp [last,excursion]; omega,
          a.trans b.symm,?_,?_,?_,?_⟩
  · intro x
    simp only [c,d,run,id_eq]
    exact commute _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · intro x
    have one : (2*(g : Int)+1)%(2*g) = 1 := by
      rw [Int.add_emod, Int.emod_self, Int.zero_add, Int.emod_emod]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    obtain ⟨u,v⟩ := small (2*g) (by omega)
    simp only [position,c,d,run,wrap,a,b,Int.zero_emod,u,v,one]
    rw [commute _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  · intro h
    have e := h 0
    obtain ⟨u,v⟩ := small (2*g+1) (by omega)
    simp only [position,c,d,run,wrap,a,b,Int.zero_emod,u,v,Int.emod_self,
      Int.sub_zero,RingTest.flip] at e
    grind
  · intro n hn x
    obtain ⟨u,v⟩ := small n (by omega)
    have hi : (2*(g : Int)+1)%n = 2*g+1 := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [position,c,d,run,wrap,a,b,Int.zero_emod,u,v,hi]
    rw [commute _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]

#print axioms missed_size
end LocalGate.Boundary
