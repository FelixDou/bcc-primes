import ZsRoute

/-!
# ZetaContour (n43, the paper line 1097), proved directly from `FordZeta` and `ZetaRight`

`ArcsZSRoute.ZetaContour : FordZeta → ZetaRight → ∀ η u σ τ, 0 ≤ η → η ≤ 1/2 → 1 - η ≤ σ → 3 ≤ |τ| → |τ| ≤ 2u →
‖ζ(σ + iτ)‖ ≤ zbd η u`, `zbd η u = 82 (2u)^{4.45 η^{3/2}} log(2u + 2)`.
* `σ ≤ 1` (then `σ ≥ 1/2`): `FordZeta`, with `riemannZeta_conj` for `τ ≤ -3`; then `(1-σ)^{3/2} ≤ η^{3/2}`,
 `|τ|^a ≤ (2u)^a`, `(log |τ|)^{2/3} ≤ log |τ| ≤ log(2u+2)` (as `log |τ| ≥ log 3 > 1`) and `76.2 ≤ 82`.
* `σ > 1`: `ZetaRight` gives `5 log(|τ| + 2) ≤ 5 log(2u + 2)`, and `(2u)^{4.45 η^{3/2}} ≥ 1` as `2u ≥ 3`.
No `--uses`: `FordZeta` and `ZetaRight` are the premises of the statement itself.
-/

namespace ZsContour695

open ArcsZS ArcsZSPlan ArcsZSRoute Complex

/-- `FordZeta` in the lower half-plane, by `riemannZeta_conj`. -/
theorem ford_neg (hF : FordZeta) (σ τ : ℝ) (hτ : τ ≤ -3) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      76.2 * (-τ) ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log (-τ) ^ (2 / 3 : ℝ) := by
  have h := hF σ (-τ) (by linarith) h1 h2
  have hc : (σ : ℂ) + (τ : ℂ) * I = (starRingEnd ℂ) ((σ : ℂ) + ((-τ : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hc, riemannZeta_conj, Complex.norm_conj]
  exact h

/-- `FordZeta` for `3 ≤ |τ|` in either half-plane. -/
theorem ford_abs (hF : FordZeta) (σ τ : ℝ) (hτ : 3 ≤ |τ|) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 1) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      76.2 * |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |τ| ^ (2 / 3 : ℝ) := by
  rcases le_or_gt 0 τ with h | h
  · rw [abs_of_nonneg h] at hτ ⊢
    exact hF σ τ hτ h1 h2
  · rw [abs_of_neg h] at hτ ⊢
    exact ford_neg hF σ τ (by linarith) h1 h2

theorem contour (hF : FordZeta) (hZR : ZetaRight) (η u σ τ : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hσ : 1 - η ≤ σ) (hτ3 : 3 ≤ |τ|) (hτu : |τ| ≤ 2 * u) :
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ zbd η u := by
  unfold zbd
  have he0 : (0 : ℝ) ≤ 4.45 * η ^ (3 / 2 : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hη0 _)
  have h2u3 : (3 : ℝ) ≤ 2 * u := le_trans hτ3 hτu
  have h2u0 : (0 : ℝ) ≤ 2 * u := by linarith
  have hpow1 : (1 : ℝ) ≤ (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) := Real.one_le_rpow (by linarith) he0
  have hlog0 : 0 ≤ Real.log (2 * u + 2) := Real.log_nonneg (by linarith)
  rcases le_or_gt σ 1 with hσ1 | hσ1
  · -- `σ ≤ 1`: Ford.
    have hF' := ford_abs hF σ τ hτ3 (by linarith) hσ1
    have hτ1 : (1 : ℝ) ≤ |τ| := by linarith
    have hexp : 4.45 * (1 - σ) ^ (3 / 2 : ℝ) ≤ 4.45 * η ^ (3 / 2 : ℝ) := by
      have : (1 - σ) ^ (3 / 2 : ℝ) ≤ η ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      linarith
    have hA : |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) ≤ (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hτ1 hexp)
        (Real.rpow_le_rpow (abs_nonneg _) hτu he0)
    have hlog1 : (1 : ℝ) ≤ Real.log |τ| := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact le_trans (by have := Real.exp_one_lt_d9; linarith) hτ3
    have hB : Real.log |τ| ^ (2 / 3 : ℝ) ≤ Real.log (2 * u + 2) := by
      calc Real.log |τ| ^ (2 / 3 : ℝ) ≤ Real.log |τ| ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
        _ = Real.log |τ| := Real.rpow_one _
        _ ≤ Real.log (2 * u + 2) := Real.log_le_log (by linarith) (by linarith)
    have hB0 : 0 ≤ Real.log |τ| ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hP0 : (0 : ℝ) ≤ (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) := by linarith
    calc ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖
        ≤ 76.2 * |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |τ| ^ (2 / 3 : ℝ) := hF'
      _ ≤ 76.2 * (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) * Real.log (2 * u + 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hB hB0
          exact mul_nonneg (by norm_num) hP0
      _ ≤ 82 * (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) * Real.log (2 * u + 2) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          exact mul_le_mul_of_nonneg_right (by norm_num) hP0
  · -- `σ > 1`: ZetaRight.
    have hR := hZR σ τ hσ1.le (by linarith)
    have hl : Real.log (|τ| + 2) ≤ Real.log (2 * u + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    calc ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 5 * Real.log (|τ| + 2) := hR
      _ ≤ 82 * 1 * Real.log (2 * u + 2) := by nlinarith
      _ ≤ 82 * (2 * u) ^ (4.45 * η ^ (3 / 2 : ℝ)) * Real.log (2 * u + 2) := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          exact mul_le_mul_of_nonneg_left hpow1 (by norm_num)

/-- `ArcsZSRoute.ZetaContour` holds. -/
theorem zetaContour : ZetaContour :=
  fun hF hZR η u σ τ h1 h2 h3 h4 h5 => contour hF hZR η u σ τ h1 h2 h3 h4 h5

end ZsContour695
