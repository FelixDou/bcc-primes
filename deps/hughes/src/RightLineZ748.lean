import MsChain
import MsInvLParts

/-!
# unit: RightLineZ (n78, the paper line 863 at `q = 1`) through the gate, from FarRight (n71)

For `α > 1` and every real `v`, `s = α + iv` has `Re s > 1`, so `s ≠ 1` and `invZ s = ζ(s)⁻¹`.
Continuity: `ζ` is differentiable off `1` (`differentiableAt_riemannZeta`) and non-zero on `Re s > 1`
(`riemannZeta_ne_zero_of_one_lt_re`). Bound: `FarRight` (n71) for the character mod `1`, whose `L`-function is `ζ`
(`DirichletCharacter.LFunction_modOne_eq`), gives `‖ζ(s)⁻¹‖ ≤ 1 + 1/(Re s - 1) = 1 + 1/(α - 1)`.
-/

open Complex

namespace RightLineZ748

open ArcsMSCore ArcsMSChain ArcsMSInvL

/-- **RightLineZ** (n78) from `FarRight` (n71). -/
theorem main (hF : FarRight) : RightLineZ := by
  intro α hα
  have hs : ∀ v : ℝ, 1 < ((α : ℂ) + (v : ℂ) * I).re := by
    intro v
    simpa using hα
  have hne1 : ∀ v : ℝ, ((α : ℂ) + (v : ℂ) * I) ≠ 1 := by
    intro v e
    have hre := congrArg Complex.re e
    simp at hre
    linarith
  have heq : ∀ v : ℝ, invZ ((α : ℂ) + (v : ℂ) * I) = (riemannZeta ((α : ℂ) + (v : ℂ) * I))⁻¹ := by
    intro v
    rw [invZ, Function.update_of_ne (hne1 v)]
  refine ⟨?_, ?_⟩
  · have hfun : (fun v : ℝ => invZ ((α : ℂ) + (v : ℂ) * I)) =
        fun v : ℝ => (riemannZeta ((α : ℂ) + (v : ℂ) * I))⁻¹ := funext heq
    rw [hfun]
    have hlin : Continuous (fun v : ℝ => (α : ℂ) + (v : ℂ) * I) := by fun_prop
    have hz : Continuous (fun v : ℝ => riemannZeta ((α : ℂ) + (v : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro v
      exact ContinuousAt.comp (f := fun v : ℝ => (α : ℂ) + (v : ℂ) * I) (g := riemannZeta)
        (differentiableAt_riemannZeta (hne1 v)).continuousAt hlin.continuousAt
    exact hz.inv₀ (fun v => riemannZeta_ne_zero_of_one_lt_re (hs v))
  · intro v
    rw [heq v]
    obtain ⟨_, hb⟩ := hF 1 (1 : DirichletCharacter ℂ 1) ((α : ℂ) + (v : ℂ) * I) (hs v)
    rw [DirichletCharacter.LFunction_modOne_eq] at hb
    simpa using hb

end RightLineZ748
