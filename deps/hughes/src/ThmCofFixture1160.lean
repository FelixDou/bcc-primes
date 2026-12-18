import ThmCofPins

namespace ThmCofFixture1160

private def positions : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    have he : z = Count.e1 := Finset.mem_singleton.mp hz
    subst z
    norm_num [Count.Primitive, Count.e1]
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    have he : z = Count.e1 := Finset.mem_singleton.mp hz
    have he' : z' = Count.e1 := Finset.mem_singleton.mp hz'
    subst z
    subst z'
    norm_num [Count.tau, Count.e1]

private def companions : Count.CompanionChoice positions where
  w := fun _ => (0, 1)
  det_one := by
    intro z
    have he : z.val = Count.e1 := Finset.mem_singleton.mp z.property
    simp [he, Count.det, Count.e1]

def makeData (K : ℕ) (band : Fin K → Finset ℕ) (w : Fin K → ℝ) : Dirty.Data where
  K := K
  J := 0
  band := band
  w := w
  ρ := 0
  Zz := positions
  W := companions

end ThmCofFixture1160
