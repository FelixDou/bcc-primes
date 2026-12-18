import FoldKerInvTransform806

open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

theorem doubleAngular_eq (K : ℝ → ℝ → ℂ) (v s : ℝ) :
    doubleAngular K v s = (2 * π : ℂ)⁻¹ * (2 * π : ℂ)⁻¹ *
      ∫ q : ℝ, ∫ z : ℝ, K z q * Complex.exp (-((s : ℂ) * z * I)) *
        Complex.exp (-((v : ℂ) * q * I)) := by
  unfold doubleAngular
  rw [angular_eq]
  have hp : ∀ q : ℝ,
      angular (fun z => K z q) s * Complex.exp (-((v : ℂ) * q * I)) =
      (2 * π : ℂ)⁻¹ * ∫ z : ℝ,
        K z q * Complex.exp (-((s : ℂ) * z * I)) *
          Complex.exp (-((v : ℂ) * q * I)) := by
    intro q
    rw [angular_eq, integral_mul_const]
    ring
  simp_rw [hp]
  rw [integral_const_mul]
  ring

/-- Fubini exposes the other pure slice, without differentiating a partial transform. -/
theorem doubleAngular_swap (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) (hcK : HasCompactSupport (Function.uncurry K))
    (v s : ℝ) :
    doubleAngular K v s = doubleAngular (fun q z => K z q) s v := by
  let f : ℝ → ℝ → ℂ := fun z q =>
    K z q * Complex.exp (-((s : ℂ) * z * I)) * Complex.exp (-((v : ℂ) * q * I))
  have hfc : Continuous (Function.uncurry f) := by
    exact (hK.mul (by fun_prop)).mul (by fun_prop)
  have hfcs : HasCompactSupport (Function.uncurry f) :=
    (hcK.mul_right).mul_right
  have hs := integral_integral_swap_of_hasCompactSupport (μ := volume) (ν := volume) hfc hfcs
  rw [doubleAngular_eq, doubleAngular_eq]
  congr 1
  calc
    (∫ q : ℝ, ∫ z : ℝ, K z q * Complex.exp (-((s : ℂ) * z * I)) *
        Complex.exp (-((v : ℂ) * q * I))) =
      ∫ z : ℝ, ∫ q : ℝ, K z q * Complex.exp (-((s : ℂ) * z * I)) *
        Complex.exp (-((v : ℂ) * q * I)) := hs.symm
    _ = ∫ z : ℝ, ∫ q : ℝ, K z q * Complex.exp (-((v : ℂ) * q * I)) *
        Complex.exp (-((s : ℂ) * z * I)) := by
      congr 1; ext z
      congr 1; ext q
      ring


end FoldKer792806
