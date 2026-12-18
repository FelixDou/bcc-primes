import MsChain

namespace ArcsMSContour746
open Complex ArcsMSCore ArcsMSChain

/-- Pointwise domination; no regularity of `G` is used. -/
theorem norm_fg_le (hK : KernelDom) {G : ℂ → ℂ} {h y σ t B : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hσ : 3 / 4 ≤ σ) (hσ2 : σ ≤ 2)
    (hy : 0 < y) (hB : ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B) :
    ‖FG G h y ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      B * y ^ σ * (16 / (h * (1 + t ^ 2))) := by
  have hp : ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ = y ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp
  unfold FG
  rw [norm_mul, norm_mul, hp]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hy.le _))
    (hK h σ t hh hh1 hσ hσ2) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans hB) (Real.rpow_nonneg hy.le _))

end ArcsMSContour746
