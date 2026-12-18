import Mathlib

/-!
# Residue helper for the Perron kernel (ZetaSum; the paper line 1093, the step [MV, Cor. 5.3])

Mathlib has Cauchy's theorem for rectangles only without poles (`Complex.integral_boundary_rect_eq_zero_of_*`)
and no residue theorem for rectangles. `RectInv` is the one missing residue: the boundary integral of `s⁻¹`
round the rectangle `[-c, c] × [-T, T]`, written exactly in the form of
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` (bottom - top + I • right - I • left), is `2πi`.
-/

namespace ArcsZSR

open Complex

/-- `∮_{∂([-c,c]×[-T,T])} s⁻¹ ds = 2πi`, for `c, T > 0`. -/
def RectInv : Prop :=
  ∀ c T : ℝ, 0 < c → 0 < T →
    (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      - (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + (T : ℂ) * I))
      + I • (∫ y : ℝ in (-T)..T, 1 / ((c : ℂ) + (y : ℂ) * I))
      - I • (∫ y : ℝ in (-T)..T, 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I)) = 2 * Real.pi * I

end ArcsZSR
