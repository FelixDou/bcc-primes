import Pins1093E

/-! The singleton fixture for `Cof2PlanPins2.PlanDefsPins` (n99): `P.points = {e1}` with companion `(0, 1)`. -/

namespace Pins1093

open Cof2Plan Finset

def Pfix : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    simp [Count.Primitive, Count.e1]
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    norm_num [Count.tau, Count.e1]

def Wfix : Count.CompanionChoice Pfix where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.1 hz
    subst hz'
    simp [Count.det, Count.e1]

theorem Pfix_points : Pfix.points = {Count.e1} := rfl

end Pins1093
