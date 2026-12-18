import MsChain

namespace MSInvHol747

open ArcsMSCore ArcsMSChain Complex Set

/-- Line 867: the translated reciprocal is holomorphic on any set avoiding
the pole of the L-function and its zeros. -/
theorem holoInvL : HoloInvL := by
  intro q _ χ t R hR s hs
  have hpole := (hR s hs).1
  have hnz := (hR s hs).2
  have dL := DirichletCharacter.differentiableAt_LFunction χ (s + (t : ℂ) * I) hpole
  have dtrans : DifferentiableAt ℂ (fun z : ℂ => z + (t : ℂ) * I) s :=
    differentiableAt_id.add (differentiableAt_const _)
  exact ((dL.inv hnz).comp s dtrans).differentiableWithinAt

end MSInvHol747
