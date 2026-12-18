import RootDecompDefs479

/-! Nonempty finite binding pins for the unchanged n49 definitions. -/
namespace RootDecompPins492
open Reg Count Dirty Engine EngineRoot RootDecomp479

noncomputable section

def singletonPositions : PositionSet 0 where
  points := {e1}
  primitive := by
    intro z hz
    have h : z = e1 := Finset.mem_singleton.mp hz
    subst z
    norm_num [Primitive, e1]
  root_mem := by simp
  ratio_bounds := by
    intro z hz z' hz'
    simp only [Finset.mem_singleton] at hz hz'
    subst z; subst z'
    norm_num [tau, e1]

def singletonCompanions : CompanionChoice singletonPositions where
  w := fun _ => (0, 1)
  det_one := by
    intro z
    have hz : z.val = e1 := Finset.mem_singleton.mp z.property
    simp [hz, det, e1]

abbrev X : Data := ⟨1, 1, fun _ => {2, 3, 5}, fun _ => 0, 0,
  singletonPositions, singletonCompanions⟩

def q2 : Site X := ⟨0, 2, by norm_num [P, X]⟩
def q3 : Site X := ⟨0, 3, by norm_num [P, X]⟩
def q5 : Site X := ⟨0, 5, by norm_num [P, X]⟩

open Classical in def G23 : Finset (Site X) := {q2, q3}
open Classical in def G25 : Finset (Site X) := {q2, q5}

def coherentPath : PathV X 1 := ![(e1, G23), ((3, 2), G25), (e1, G23)]
def incoherentPath : PathV X 1 := ![(e1, G23), ((1, 1), G25), (e1, G23)]

def k : Kern := ⟨1024, 2, fun _ => 1, fun _ => 1, fun _ => 0⟩

open Classical in
/-- Every conjunct is a closed conclusion. Both paths are genuine closed joined paths.
The good root uses both tests; at the second root only Test1 rejects the path. -/
def Pins : Prop :=
  X.K = 1 ∧ X.J = 1 ∧ X.band 0 = {2, 3, 5} ∧
  coherentPath 0 = (e1, {q2, q3}) ∧
  coherentPath 1 = ((3, 2), {q2, q5}) ∧ coherentPath 2 = coherentPath 0 ∧
  coherentPath ∈ closedPaths X 1 3 1 ∧ incoherentPath ∈ closedPaths X 1 3 1 ∧
  sitesOf X 1 coherentPath = {q2, q3, q5} ∧
  primesOf X 1 coherentPath = {2, 3, 5} ∧
  lambdaOf X 1 coherentPath 2 = none ∧ lambdaOf X 1 coherentPath 3 = none ∧
  lambdaOf X 1 coherentPath 5 = some 4 ∧ lambdaOf X 1 coherentPath 7 = none ∧
  cOf (18, 5) = 7 ∧ LineCond X 1 1 coherentPath (18, 5) ∧
  ¬ LineCond X 1 1 coherentPath (18, 7) ∧
  ¬ LineCond X (-1) 1 coherentPath (18, 5) ∧
  Coherent X 1 coherentPath ∧ ¬ Coherent X 1 incoherentPath ∧
  ¬ LineCond X 1 1 incoherentPath (18, 5) ∧
  (closedPaths X 1 1 1).card = 48 ∧
  (1024 : ℝ) ^ (0.2 : ℝ) = 4 ∧ (1024 : ℝ) ^ (-0.7 : ℝ) = 1 / 128 ∧
  (2, 1, (1/5 : ℝ)) ∈ rootBox ∧ (2, 1, (0 : ℝ)) ∈ rootBox ∧
  rhoR 1 (1/5) e1 = -1/5 ∧ rhoR 1 (1/5) (3, 2) = 4/13 ∧
  (∀ j : Fin 3,
    Test1r X k (coherentPath j).2 (rhoR 1 (1/5) (coherentPath j).1) ∧
    Test2r X (coherentPath j).2 (rhoR 1 (1/5) (coherentPath j).1)) ∧
  Vcond X k 1 1 1 1 coherentPath (2, 1, 1/5) ∧
  (∀ j : Fin 3, InW 1 1 (gEr 1 1 1 2 1 0 (coherentPath j).1) ∧
    Test2r X (coherentPath j).2 (rhoR 1 0 (coherentPath j).1)) ∧
  ¬ Test1r X k G23 (rhoR 1 0 e1) ∧
  ¬ Vcond X k 1 1 1 1 coherentPath (2, 1, 0)

end
end RootDecompPins492
