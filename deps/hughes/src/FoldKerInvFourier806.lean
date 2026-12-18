import Mathlib

open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

/-- Fourier transform with angular frequency and inverse normalization. -/
noncomputable def angular (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * 𝓕 f (u / (2 * π))

theorem angular_eq (f : ℝ → ℂ) (u : ℝ) :
    angular f u = (2 * π : ℂ)⁻¹ *
      ∫ x : ℝ, f x * Complex.exp (-((u : ℂ) * x * I)) := by
  unfold angular
  congr 1
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; ext x
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp

theorem continuous_fourier {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp <;> fun_prop) hf

theorem continuous_angular {f : ℝ → ℂ} (hf : Integrable f) : Continuous (angular f) :=
  continuous_const.mul ((continuous_fourier hf).comp (continuous_id.div_const _))

theorem integrable_angular {f : ℝ → ℂ} (hf : Integrable (𝓕 f)) :
    Integrable (angular f) := by
  exact (hf.comp_div (by positivity : (2 * π : ℝ) ≠ 0)).const_mul _

theorem angular_inversion {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hF : Integrable (𝓕 f)) (x : ℝ) :
    ∫ u : ℝ, angular f u * Complex.exp ((u : ℂ) * x * I) = f x := by
  have hp : 0 < (2 * π : ℝ) := by positivity
  set h : ℝ → ℂ := fun ξ => ((2 * π : ℂ)⁻¹ * 𝓕 f ξ) *
    Complex.exp (↑(2 * π * (ξ * x)) * I)
  have key : ∀ u : ℝ, angular f u * Complex.exp ((u : ℂ) * x * I) =
      h (u / (2 * π)) := by
    intro u
    dsimp [angular, h]
    congr 2
    push_cast
    field_simp
  simp_rw [key]
  rw [Measure.integral_comp_div h (2 * π), abs_of_pos hp]
  have hinv := congrFun (Continuous.fourierInv_fourier_eq hc hi hF) x
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv, ← integral_smul]
  congr 1; ext ξ
  simp only [h, smul_eq_mul, Complex.real_smul]
  have e1 : (inner ℝ ξ x : ℝ) = ξ * x := by simp [mul_comm]
  rw [e1]
  push_cast
  field_simp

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

theorem integrable_fourier_C2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : Integrable (𝓕 f) := by
  let C := (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖
  have hb : ∀ u : ℝ, ‖𝓕 f u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + u ^ 2), mul_comm]
    exact Real.one_add_sq_mul_norm_fourier_le hf (integrable_iteratedDeriv hf hc) u
  exact (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_fourier (hf.continuous.integrable_of_hasCompactSupport hc)).aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

/-- Two genuinely one-dimensional inversions; no interchange of integrals is used.
The remaining analytic hypotheses on the partial transform are visible. -/
theorem two_inversions (K : ℝ → ℝ → ℂ)
    (hKc : ∀ q, Continuous (fun z => K z q))
    (hKi : ∀ q, Integrable (fun z => K z q))
    (hKF : ∀ q, Integrable (𝓕 (fun z => K z q)))
    (hAc : ∀ s, Continuous (fun q => angular (fun z => K z q) s))
    (hAi : ∀ s, Integrable (fun q => angular (fun z => K z q) s))
    (hAF : ∀ s, Integrable (𝓕 (fun q => angular (fun z => K z q) s)))
    (z q : ℝ) :
    K z q = ∫ s : ℝ, ∫ v : ℝ,
      angular (fun q' => angular (fun z' => K z' q') s) v *
        Complex.exp ((v : ℂ) * q * I) * Complex.exp ((s : ℂ) * z * I) := by
  rw [← angular_inversion (hKc q) (hKi q) (hKF q) z]
  congr 1; ext s
  rw [integral_mul_const]
  congr 1
  exact (angular_inversion (hAc s) (hAi s) (hAF s) q).symm


end FoldKer792806
