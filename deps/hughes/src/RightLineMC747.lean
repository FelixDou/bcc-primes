import MsChain
import MsInvLParts

namespace MSRight747

open ArcsMSCore ArcsMSChain ArcsMSInvL Complex Set

/-- Line 863: continuity on the entire right line, and the uniform bound
provided by the separately frozen FarRight statement (n71). -/
theorem rightLineMC (hfar : FarRight) : RightLineMC := by
  intro q _ χ t α hα
  have hre (v : ℝ) : (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I).re = α := by simp
  have hgt (v : ℝ) : 1 < (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I).re := by
    rw [hre]
    exact hα
  constructor
  · rw [continuous_iff_continuousAt]
    intro v
    have hne : ((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I ≠ 1 := by
      intro he
      have he' := congrArg Complex.re he
      simp only [hre, one_re] at he'
      linarith
    have dL := DirichletCharacter.differentiableAt_LFunction χ
      (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I) (Or.inl hne)
    have hnz := (hfar q χ _ (hgt v)).1
    have dc : ContinuousAt (fun z : ℂ => (DirichletCharacter.LFunction χ z)⁻¹)
        (((α : ℂ) + (v : ℂ) * I) + (t : ℂ) * I) :=
      (dL.inv hnz).continuousAt
    have dl : ContinuousAt
        (fun w : ℝ => ((α : ℂ) + (w : ℂ) * I) + (t : ℂ) * I) v := by fun_prop
    have cc : ContinuousAt (fun w : ℝ =>
        (DirichletCharacter.LFunction χ
          (((α : ℂ) + (w : ℂ) * I) + (t : ℂ) * I))⁻¹) v :=
      ContinuousAt.comp
        (g := fun z : ℂ => (DirichletCharacter.LFunction χ z)⁻¹)
        (f := fun w : ℝ => ((α : ℂ) + (w : ℂ) * I) + (t : ℂ) * I) dc dl
    exact cc
  · intro v
    simpa only [invL, hre] using (hfar q χ _ (hgt v)).2

end MSRight747
