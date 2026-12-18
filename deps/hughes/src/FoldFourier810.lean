import Mathlib
/-! unit: Fourier helpers adapted from the n35 prototypes, under a fresh namespace.
P1 decay: f ∈ C², compact support ⇒ (1+u²)‖𝓕 f u‖ ≤ ‖f‖₁ + (4π²)⁻¹‖f''‖₁
P2 𝓕 f integrable, with ‖𝓕 f‖₁ ≤ π·(‖f‖₁ + (4π²)⁻¹‖f''‖₁)
P3 ghat(u) = (2π)⁻¹∫ G v e^{-iuv} dv = (2π)⁻¹ 𝓕 G (u/(2π))
P4 ∫ ghat(u) y^{iu} du = G (log y) for y > 0 (Mathlib inversion + dilation u = 2πξ)
-/
open MeasureTheory Complex Real FourierTransform

namespace FoldFourier810

theorem hcs_iteratedDeriv {f : ℝ → ℂ} (hc : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hc
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem integrable_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hc : HasCompactSupport f) : ∀ k ≤ n, Integrable (iteratedDeriv k f) := by
  intro k hk
  exact (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    (hcs_iteratedDeriv hc k)

/-- P1. -/
theorem decay2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (u : ℝ) :
    (1 + u ^ 2) * ‖𝓕 f u‖ ≤ (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖ :=
  Real.one_add_sq_mul_norm_fourier_le hf (integrable_iteratedDeriv hf hc) u

theorem continuous_fourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp <;> fun_prop) hf

/-- P2. -/
theorem integrable_fourier_C2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Integrable (𝓕 f) ∧
      ∫ u, ‖𝓕 f u‖ ≤ π * ((∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖) := by
  set C := (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖ with hC
  have hint : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hb : ∀ u : ℝ, ‖𝓕 f u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u
    have h1 : 0 < 1 + u ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h1, mul_comm]
    exact decay2 hf hc u
  have hI : Integrable (𝓕 f) :=
    (integrable_inv_one_add_sq.const_mul C).mono'
      (continuous_fourier_of_integrable hint).aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  refine ⟨hI, ?_⟩
  calc ∫ u, ‖𝓕 f u‖ ≤ ∫ u, C * (1 + u ^ 2)⁻¹ :=
        integral_mono hI.norm (integrable_inv_one_add_sq.const_mul C) hb
    _ = π * C := by rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]

/-- P3: the paper's ĝ in terms of Mathlib's 𝓕 (𝓕 f ξ = ∫ e^{-2πi v ξ} f v dv). -/
theorem ghat_eq (G : ℝ → ℂ) (u : ℝ) :
    (2 * π : ℂ)⁻¹ * ∫ v : ℝ, G v * Complex.exp (-((u : ℂ) * v * I)) =
      (2 * π : ℂ)⁻¹ * 𝓕 G (u / (2 * π)) := by
  congr 1
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; ext v
  rw [smul_eq_mul, mul_comm]
  congr 2
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp

/-- P4: inversion in the form g(y) = ∫ ĝ(u) y^{iu} du, with G = g ∘ exp. -/
theorem ghat_inversion {G : ℝ → ℂ} (hc : Continuous G) (hi : Integrable G)
    (hF : Integrable (𝓕 G)) {y : ℝ} (hy : 0 < y) :
    ∫ u : ℝ, ((2 * π : ℂ)⁻¹ * 𝓕 G (u / (2 * π))) * (y : ℂ) ^ ((u : ℂ) * I) =
      G (Real.log y) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set h : ℝ → ℂ := fun ξ => ((2 * π : ℂ)⁻¹ * 𝓕 G ξ) *
      Complex.exp (↑(2 * π * (ξ * Real.log y)) * I) with hh
  have key : ∀ u : ℝ, ((2 * π : ℂ)⁻¹ * 𝓕 G (u / (2 * π))) * (y : ℂ) ^ ((u : ℂ) * I) =
      h (u / (2 * π)) := by
    intro u
    simp only [hh]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le]
    congr 1
    push_cast
    field_simp
  simp_rw [key]
  rw [Measure.integral_comp_div h (2 * π), abs_of_pos h2pi]
  have hinv := congrFun (Continuous.fourierInv_fourier_eq hc hi hF) (Real.log y)
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv, ← integral_smul]
  congr 1; ext ξ
  simp only [hh, smul_eq_mul, Complex.real_smul]
  have e1 : (inner ℝ ξ (Real.log y) : ℝ) = ξ * Real.log y := by
    simp [mul_comm]
  rw [e1]
  push_cast
  field_simp


end FoldFourier810
