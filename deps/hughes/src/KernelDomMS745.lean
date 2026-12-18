import MsChain

/-!
# Mellin, unit: C3 `KernelDom` (node n54), the paper line 863

`‖ker h (σ + t i)‖ ≤ 16 / (h (1 + t²))` for `0 < h ≤ 1`, `3/4 ≤ σ ≤ 2` and real `t`, with `ker` the frozen
`ArcsMSCore.ker`. The argument is that of ZetaSum n36 (another stage), written again here under a
fresh namespace with fresh declaration names:
* numerator: `‖(1+h)^{s+1} - 1‖ ≤ (1+h)^{σ+1} + 1 ≤ 2^3 + 1 = 9` (`h ≤ 1`, `σ ≤ 2`);
* denominator: `‖s‖ ‖s+1‖ ≥ ‖s‖² = σ² + t² ≥ (9/16)(1 + t²)` (`σ ≥ 3/4`);
* so `‖ker h s‖ ≤ 9 / (h (9/16)(1 + t²)) = 16 / (h (1 + t²))`.
-/

namespace ArcsMSC3KD745

open Complex ArcsMSCore

/-- `‖σ + t i‖² = σ² + t²`. -/
lemma vline_sq (σ t : ℝ) :
    ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

/-- `‖(σ + t i) + 1‖² = (σ + 1)² + t²`. -/
lemma vline_succ_sq (σ t : ℝ) :
    ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

/-- The denominator bound: `(9/16)(1 + t²) ≤ ‖s‖ ‖s + 1‖` for `s = σ + t i`, `σ ≥ 3/4`. -/
lemma den_ge (σ t : ℝ) (hσ : 3 / 4 ≤ σ) :
    (9 / 16 : ℝ) * (1 + t ^ 2) ≤
      ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by
  have e1 := vline_sq σ t
  have e2 := vline_succ_sq σ t
  have hle : ‖(σ : ℂ) + (t : ℂ) * I‖ ≤ ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by
    nlinarith [norm_nonneg ((σ : ℂ) + (t : ℂ) * I),
      norm_nonneg (((σ : ℂ) + (t : ℂ) * I) + 1)]
  have hsq : ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I‖ ≤
      ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ :=
    mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hσ2 : (9 / 16 : ℝ) ≤ σ ^ 2 := by nlinarith
  nlinarith [sq_nonneg t]

/-- The numerator bound: `‖(1+h)^{s+1} - 1‖ ≤ 9` for `0 < h ≤ 1`, `σ ≤ 2`. -/
lemma num_le (h σ t : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hσ : σ ≤ 2) :
    ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) - 1‖ ≤ 9 := by
  have hpos : 0 < 1 + h := by linarith
  have hone : 1 ≤ 1 + h := by linarith
  have hrp : (1 + h) ^ (σ + 1) ≤ 8 := by
    calc
      (1 + h) ^ (σ + 1) ≤ (1 + h) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hone (by linarith)
      _ = (1 + h) ^ (3 : ℕ) := Real.rpow_natCast _ _
      _ ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hpos.le (by linarith) _
      _ = 8 := by norm_num
  calc
    ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) - 1‖ ≤
        ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = (1 + h) ^ (σ + 1) + 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    _ ≤ 9 := by linarith

/-- **C3** `KernelDom` (n54). -/
theorem kernelDom : ArcsMSChain.KernelDom := by
  intro h σ t hh hh1 hσ hσ2
  have hD := den_ge σ t hσ
  have hN := num_le h σ t hh hh1 hσ2
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hD0 : 0 < ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by linarith
  have hhD : 0 < h * (‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖) :=
    mul_pos hh hD0
  rw [ArcsMSCore.ker, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh, mul_assoc]
  apply (div_le_iff₀ hhD).2
  apply le_trans hN
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hh h1t)).2
  nlinarith [mul_le_mul_of_nonneg_left hD hh.le]

end ArcsMSC3KD745
