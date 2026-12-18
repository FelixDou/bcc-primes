import Mathlib

open Complex Real MeasureTheory

namespace FoldModulation810

noncomputable def osc (μ v : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * (μ : ℂ) * (Real.exp v : ℂ))

lemma osc_norm (μ v : ℝ) : ‖osc μ v‖ = 1 := by
  simp [osc, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma osc_smooth (μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (osc μ) := by
  have hreal : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (Real.exp v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
  unfold osc
  fun_prop

lemma osc_deriv (μ v : ℝ) : HasDerivAt (osc μ)
    ((2 * Real.pi * I * (μ : ℂ)) * (Real.exp v : ℂ) * osc μ v) v := by
  convert (((Real.hasDerivAt_exp v).ofReal_comp.const_mul (2 * Real.pi * I * (μ : ℂ))).cexp) using 1 <;>
    first | rfl | (simp only [osc]; ring)

lemma first_deriv {a : ℝ → ℂ} (ha : Differentiable ℝ a) (μ v : ℝ) :
    deriv (fun v => a v * osc μ v) v =
      (deriv a v + (2 * Real.pi * I * (μ : ℂ)) * (Real.exp v : ℂ) * a v) * osc μ v := by
  convert ((ha v).hasDerivAt.mul (osc_deriv μ v)).deriv using 1 <;> ring

lemma second_deriv {a : ℝ → ℂ} (ha : Differentiable ℝ a) (ha' : Differentiable ℝ (deriv a))
    (μ v : ℝ) :
    iteratedDeriv 2 (fun v => a v * osc μ v) v =
      (deriv (deriv a) v +
        (μ : ℂ) * ((2 * Real.pi * I) *
          (2 * deriv a v * (Real.exp v : ℂ) + a v * (Real.exp v : ℂ))) +
        (μ : ℂ) ^ (2 : ℕ) * ((2 * Real.pi * I) ^ (2 : ℕ) * a v * (Real.exp v : ℂ) ^ (2 : ℕ))) * osc μ v := by
  have hfirst : deriv (fun v => a v * osc μ v) =
      fun v => (deriv a v + (2 * Real.pi * I * (μ : ℂ)) * (Real.exp v : ℂ) * a v) * osc μ v :=
    funext (first_deriv ha μ)
  have hd := ((ha' v).hasDerivAt.add
    ((((Real.hasDerivAt_exp v).ofReal_comp.const_mul (2 * Real.pi * I * (μ : ℂ))).mul
      (ha v).hasDerivAt))).mul (osc_deriv μ v)
  rw [show iteratedDeriv 2 (fun v => a v * osc μ v) = deriv (deriv (fun v => a v * osc μ v)) by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero], hfirst]
  convert hd.deriv using 1 <;> (try dsimp only [Pi.mul_apply, Pi.add_apply]) <;> ring

lemma quadratic_norm_bound (a b c : ℂ) (μ : ℝ) :
    ‖a + (μ : ℂ) * b + (μ : ℂ) ^ (2 : ℕ) * c‖ ≤
      (‖a‖ + ‖b‖ + ‖c‖) * (1 + |μ|) ^ 2 := by
  calc
    _ ≤ ‖a‖ + |μ| * ‖b‖ + |μ| ^ 2 * ‖c‖ := by
      have := norm_add_le (a + (μ : ℂ) * b) ((μ : ℂ) ^ (2 : ℕ) * c)
      have := norm_add_le a ((μ : ℂ) * b)
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using
        (norm_add_le (a + (μ : ℂ) * b) ((μ : ℂ) ^ (2 : ℕ) * c)).trans
          (add_le_add (norm_add_le a ((μ : ℂ) * b)) le_rfl)
    _ ≤ _ := by
      have hm : 0 ≤ |μ| := abs_nonneg μ
      have h1 : 1 ≤ (1 + |μ|) ^ 2 := by nlinarith
      have h2 : |μ| ≤ (1 + |μ|) ^ 2 := by nlinarith [sq_nonneg |μ|]
      have h3 : |μ| ^ 2 ≤ (1 + |μ|) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg a),
        mul_le_mul_of_nonneg_left h2 (norm_nonneg b),
        mul_le_mul_of_nonneg_left h3 (norm_nonneg c)]

lemma uniform_second_L1 {a : ℝ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hac : HasCompactSupport a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ μ : ℝ,
      (∫ v : ℝ, ‖iteratedDeriv 2 (fun v => a v * osc μ v) v‖) ≤ D * (1 + |μ|) ^ 2 := by
  let b : ℝ → ℂ := fun v => (2 * Real.pi * I) *
    (2 * deriv a v * (Real.exp v : ℂ) + a v * (Real.exp v : ℂ))
  let c : ℝ → ℂ := fun v => (2 * Real.pi * I) ^ (2 : ℕ) * a v * (Real.exp v : ℂ) ^ (2 : ℕ)
  have had : ContDiff ℝ (⊤ : ℕ∞) (deriv a) := (contDiff_infty_iff_deriv.mp ha).2
  have hadd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv a)) := (contDiff_infty_iff_deriv.mp had).2
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hbc : HasCompactSupport b := by
    exact ((hac.deriv.mul_left.mul_right).add hac.mul_right).mul_left
  have hcc : HasCompactSupport c := hac.mul_left.mul_right
  have hi0 : Integrable (deriv (deriv a)) := hadd.continuous.integrable_of_hasCompactSupport hac.deriv.deriv
  have hi1 : Integrable b := hb.integrable_of_hasCompactSupport hbc
  have hi2 : Integrable c := hc.integrable_of_hasCompactSupport hcc
  refine ⟨(∫ v, ‖deriv (deriv a) v‖) + (∫ v, ‖b v‖) + (∫ v, ‖c v‖), by positivity, ?_⟩
  intro μ
  have hbound : ∀ v : ℝ, ‖iteratedDeriv 2 (fun v => a v * osc μ v) v‖ ≤
      (‖deriv (deriv a) v‖ + ‖b v‖ + ‖c v‖) * (1 + |μ|) ^ 2 := by
    intro v
    rw [second_deriv (contDiff_infty_iff_deriv.mp ha).1 (contDiff_infty_iff_deriv.mp had).1,
      norm_mul, osc_norm, mul_one]
    exact quadratic_norm_bound _ _ _ μ
  calc
    _ ≤ ∫ v, (‖deriv (deriv a) v‖ + ‖b v‖ + ‖c v‖) * (1 + |μ|) ^ 2 :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => norm_nonneg _))
        (((hi0.norm.add hi1.norm).add hi2.norm).mul_const _) (Filter.Eventually.of_forall hbound)
    _ = _ := by
      have he0 := integral_add hi0.norm hi1.norm
      have he1 := integral_add (hi0.norm.add hi1.norm) hi2.norm
      dsimp only [Pi.add_apply] at he0 he1
      rw [integral_mul_const, he1, he0]


end FoldModulation810
