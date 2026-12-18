import ZsRoute

namespace BoundsTools703
open Complex ArcsZSRoute

/-- Only the scalar majorant needs to be integrable in the later integral comparisons. -/
theorem norm_F_le (hK : KernelDom) {h y u σ t B : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hσ : 3 / 4 ≤ σ) (hσ2 : σ ≤ 2)
    (hy : 0 < y)
    (hB : ‖riemannZeta ((σ : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ≤ B) :
    ‖F h y u ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      B * y ^ σ * (16 / (h * (1 + t ^ 2))) := by
  have hz : (σ : ℂ) + (t : ℂ) * I - (u : ℂ) * I =
      (σ : ℂ) + ((t - u : ℝ) : ℂ) * I := by push_cast; ring
  have hp : ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ = y ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp
  unfold F
  rw [norm_mul, norm_mul, hz, hp]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hy.le _))
    (hK h σ t hh hh1 hσ hσ2) (norm_nonneg _) 
    (mul_nonneg ((norm_nonneg _).trans hB) (Real.rpow_nonneg hy.le _))

end BoundsTools703
