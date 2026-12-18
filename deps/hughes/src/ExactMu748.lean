import MsChain

/-!
# unit: ExactMu (n76, the paper line 863 at `q = 1`, `t = 0`) through the gate, from ExactMC (n55)

`ExactMC` at `q = 1`, `t = 0` gives `smo χ 0 h y = (1/2π) ∫ FG (invL χ 0) h y (α + iv) dv`. On the line
`Re s = α > 1` we have `s ≠ 1`, so `invZ s = ζ(s)⁻¹`, and `invL χ 0 s = L(s, χ)⁻¹ = ζ(s)⁻¹` for `χ` mod `1`
(`DirichletCharacter.LFunction_modOne_eq`). The two integrands agree at every `v`.
-/

open MeasureTheory Complex

namespace ExactMu748

open ArcsMSCore ArcsMSChain

/-- On `Re s > 1` (indeed at every `s ≠ 1`), Mstt's integrand at `q = 1`, `t = 0` is MuKF's. -/
lemma FG_modOne (χ : DirichletCharacter ℂ 1) (h y : ℝ) {s : ℂ} (hs : s ≠ 1) :
    FG (invL χ 0) h y s = FG invZ h y s := by
  unfold FG invL invZ
  rw [Function.update_of_ne hs, DirichletCharacter.LFunction_modOne_eq]
  simp

/-- **ExactMu** (n76) from `ExactMC` (n55). -/
theorem main (hE : ExactMC) : ExactMu := by
  intro χ α h y ha ha2 hh hh1 hy
  rw [hE 1 χ 0 α h y ha ha2 hh hh1 hy]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  apply FG_modOne χ h y
  intro e
  have hre := congrArg Complex.re e
  simp at hre
  linarith

end ExactMu748
