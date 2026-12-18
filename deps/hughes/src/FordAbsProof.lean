import FordAbsDefs
open Complex

namespace P677F

/-- Ford in the lower half-plane, by `riemannZeta_conj`. -/
theorem ford_lower (hF : ArcsZS.FordZeta) (σ τ : ℝ) (hτ : τ ≤ -3) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      76.2 * (-τ) ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log (-τ) ^ (2 / 3 : ℝ) := by
  have h := hF σ (-τ) (by linarith) h1 h2
  have hc : (σ : ℂ) + (τ : ℂ) * I = (starRingEnd ℂ) ((σ : ℂ) + ((-τ : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hc, riemannZeta_conj, Complex.norm_conj]
  exact h

/-- Ford for `|τ| ≥ 3` in either half-plane. -/
theorem ford_abs (hF : ArcsZS.FordZeta) (σ τ : ℝ) (hτ : 3 ≤ |τ|) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      76.2 * |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |τ| ^ (2 / 3 : ℝ) := by
  rcases le_or_gt 0 τ with h | h
  · rw [abs_of_nonneg h] at hτ ⊢
    exact hF σ τ hτ h1 h2
  · rw [abs_of_neg h] at hτ ⊢
    exact ford_lower hF σ τ (by linarith) h1 h2

/-- On `1 - δ₁ ≤ σ ≤ 1` with `0 ≤ δ₁ ≤ 1/2` and `3 ≤ |τ|`: the uniform form used on the contour,
`‖ζ(σ + iτ)‖ ≤ 76.2 |τ|^{4.45 δ₁^{3/2}} log |τ|`. -/
theorem ford_uniform (hF : ArcsZS.FordZeta) (δ₁ σ τ : ℝ) (_hd0 : 0 ≤ δ₁) (hd1 : δ₁ ≤ 1 / 2)
    (hτ : 3 ≤ |τ|) (h1 : 1 - δ₁ ≤ σ) (h2 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 76.2 * |τ| ^ (4.45 * δ₁ ^ (3 / 2 : ℝ)) * Real.log |τ| := by
  have hF' := ford_abs hF σ τ hτ (by linarith) h2
  have hτ1 : (1 : ℝ) ≤ |τ| := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log |τ| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (by have := Real.exp_one_lt_d9; linarith) hτ
  have hexp : 4.45 * (1 - σ) ^ (3 / 2 : ℝ) ≤ 4.45 * δ₁ ^ (3 / 2 : ℝ) := by
    have : (1 - σ) ^ (3 / 2 : ℝ) ≤ δ₁ ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    linarith
  have hA : |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) ≤ |τ| ^ (4.45 * δ₁ ^ (3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hτ1 hexp
  have hB : Real.log |τ| ^ (2 / 3 : ℝ) ≤ Real.log |τ| := by
    calc Real.log |τ| ^ (2 / 3 : ℝ) ≤ Real.log |τ| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      _ = Real.log |τ| := Real.rpow_one _
  have hA0 : 0 ≤ |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
  have hB0 : 0 ≤ Real.log |τ| ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  calc ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖
      ≤ 76.2 * |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |τ| ^ (2 / 3 : ℝ) := hF'
    _ ≤ 76.2 * |τ| ^ (4.45 * δ₁ ^ (3 / 2 : ℝ)) * Real.log |τ| := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hB hB0
      positivity

/-- `FordAbs` holds. -/
theorem fordAbs_holds : ArcsZSF.FordAbs := fun hF σ τ hτ h1 h2 => ford_abs hF σ τ hτ h1 h2

/-- `FordUniform` holds. -/
theorem fordUniform_holds : ArcsZSF.FordUniform :=
  fun hF δ₁ σ τ hd0 hd1 hτ h1 h2 => ford_uniform hF δ₁ σ τ hd0 hd1 hτ h1 h2

end P677F
