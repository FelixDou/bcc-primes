import FoldKerInvFourier806

open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

theorem cpow_imaginary {w : ℝ} (hw : 0 < w) (t : ℝ) :
    (w : ℂ) ^ ((t : ℂ) * I) = Complex.exp ((t : ℂ) * Real.log w * I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'), ← Complex.ofReal_log hw.le]
  congr 1
  ring

theorem norm_cpow_imaginary {w : ℝ} (hw : 0 < w) (t : ℝ) :
    ‖(w : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hw]
  simp

theorem frozen_phase {X w w' : ℝ} (hX : X ≠ 0) (hw : 0 < w) (hw' : 0 < w')
    (s t : ℝ) :
    Complex.exp (((t / X : ℝ) : ℂ) * (X * (Real.log w - Real.log w') : ℝ) * I) *
        Complex.exp ((s : ℂ) * Real.log w' * I) =
      (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) := by
  rw [cpow_imaginary hw, cpow_imaginary hw', ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [show (X : ℂ) ≠ 0 by exact_mod_cast hX]
  <;> ring

/-- The factor X⁻¹ and the order of the two arguments are exactly those of KerInv.
This change of variables holds even for nonintegrable functions, because Lean's
Bochner integral and the positive dilation formula are defined in that case too. -/
theorem scaled_iterated_inverse (F : ℝ → ℝ → ℂ) {X w w' : ℝ}
    (hX : 0 < X) (hw : 0 < w) (hw' : 0 < w') :
    (X : ℂ)⁻¹ * (∫ s : ℝ, ∫ t : ℝ,
      F (t / X) s * (w : ℂ) ^ ((t : ℂ) * I) *
        (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) =
      ∫ s : ℝ, ∫ v : ℝ, F v s *
        Complex.exp ((v : ℂ) * (X * (Real.log w - Real.log w') : ℝ) * I) *
        Complex.exp ((s : ℂ) * Real.log w' * I) := by
  let H : ℝ → ℝ → ℂ := fun s v => F v s *
    Complex.exp ((v : ℂ) * (X * (Real.log w - Real.log w') : ℝ) * I) *
    Complex.exp ((s : ℂ) * Real.log w' * I)
  have hp : ∀ s t : ℝ,
      F (t / X) s * (w : ℂ) ^ ((t : ℂ) * I) *
        (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) =
      H s (t / X) := by
    intro s t
    simpa only [H, mul_assoc] using
      congrArg (fun a : ℂ => F (t / X) s * a) (frozen_phase hX.ne' hw hw' s t).symm
  simp_rw [hp]
  simp only [Measure.integral_comp_div, abs_of_pos hX, Complex.real_smul]
  rw [integral_const_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hX.ne'), one_mul]

noncomputable def kernel (φ ψ : ℝ → ℝ) (X lam z q : ℝ) : ℂ :=
  (φ (Real.exp z) * φ (Real.exp (z + q / X)) : ℝ) *
    (ψ (X * Real.exp z * (Real.exp (q / X) - 1)) : ℝ) *
    Complex.exp (2 * Real.pi * I *
      ((lam * (X * Real.exp z * (Real.exp (q / X) - 1)) : ℝ) : ℂ))

theorem kernel_at_logs (φ ψ : ℝ → ℝ) {X w w' : ℝ} (lam : ℝ)
    (hX : X ≠ 0) (hw : 0 < w) (hw' : 0 < w') (hφw : φ w = 1) (hφw' : φ w' = 1) :
    kernel φ ψ X lam (Real.log w') (X * (Real.log w - Real.log w')) =
      (ψ (X * (w - w')) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((lam * (X * (w - w')) : ℝ) : ℂ)) := by
  have hq : X * (Real.log w - Real.log w') / X = Real.log w - Real.log w' := by
    field_simp
  have hz : Real.log w' + (Real.log w - Real.log w') = Real.log w := by ring
  have hu : X * Real.exp (Real.log w') *
      (Real.exp (X * (Real.log w - Real.log w') / X) - 1) = X * (w - w') := by
    rw [hq, Real.exp_sub, Real.exp_log hw, Real.exp_log hw']
    field_simp
    <;> ring
  simp only [kernel, hq, hz, Real.exp_log hw, Real.exp_log hw', hφw, hφw',
    one_mul, mul_one]
  have hu' : X * w' * (Real.exp (Real.log w - Real.log w') - 1) = X * (w - w') := by
    simpa only [hq, Real.exp_log hw'] using hu
  rw [hu']
  simp

theorem kernel_inversion_frozen (φ ψ : ℝ → ℝ) (F : ℝ → ℝ → ℂ)
    {X w w' : ℝ} (lam : ℝ) (hX : 0 < X) (hw : 0 < w) (hw' : 0 < w')
    (hφw : φ w = 1) (hφw' : φ w' = 1)
    (hinv : ∀ z q : ℝ, kernel φ ψ X lam z q =
      ∫ s : ℝ, ∫ v : ℝ, F v s * Complex.exp ((v : ℂ) * q * I) *
        Complex.exp ((s : ℂ) * z * I)) :
    (ψ (X * (w - w')) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((lam * (X * (w - w')) : ℝ) : ℂ)) =
      (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, F (t / X) s *
        (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) := by
  rw [scaled_iterated_inverse F hX hw hw']
  rw [← hinv, kernel_at_logs φ ψ lam hX.ne' hw hw' hφw hφw']


end FoldKer792806
