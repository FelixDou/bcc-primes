import FoldKerInvFubini806

open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

/-- Exact angular normalization eliminates every 2π from the derivative multiplier. -/
theorem angular_moment_le {f : ℝ → ℂ} (n : ℕ) (hf : ContDiff ℝ n f)
    (hc : HasCompactSupport f) (v : ℝ) :
    |v| ^ n * ‖angular f v‖ ≤ (2 * π)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv n f x‖ := by
  have hp : 0 < (2 * π : ℝ) := by positivity
  have hpc : (2 * π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hm : (2 * π * I : ℂ) * ((v / (2 * π) : ℝ) : ℂ) = (v : ℂ) * I := by
    push_cast
    field_simp
    <;> ring
  have hd := congrFun (Real.fourier_iteratedDeriv (N := (n : ℕ∞)) hf
    (fun k hk => integrable_iteratedDeriv hf hc k (by exact_mod_cast hk)) (by rfl))
      (v / (2 * π))
  have hn : ‖𝓕 (iteratedDeriv n f) (v / (2 * π))‖ =
      |v| ^ n * ‖𝓕 f (v / (2 * π))‖ := by
    rw [hd, norm_smul, norm_pow, hm]
    simp
  have ha : ‖angular f v‖ = (2 * π)⁻¹ * ‖𝓕 f (v / (2 * π))‖ := by
    unfold angular
    rw [norm_mul, norm_inv]
    congr 2
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.norm_of_nonneg hp.le
  calc
    |v| ^ n * ‖angular f v‖ = (2 * π)⁻¹ * ‖𝓕 (iteratedDeriv n f) (v / (2 * π))‖ := by
      rw [ha, hn]
      ring
    _ ≤ (2 * π)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv n f x‖ :=
      mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (by positivity)


end FoldKer792806
