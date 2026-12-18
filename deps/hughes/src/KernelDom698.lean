import ZsRoute

namespace KernelDom698
open Complex ArcsZSRoute

lemma norm_sq_line (σ t : ℝ) :
    ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

lemma norm_sq_shift (σ t : ℝ) :
    ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

lemma denominator (σ t : ℝ) (hσ : 3 / 4 ≤ σ) :
    (9 / 16 : ℝ) * (1 + t ^ 2) ≤
      ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by
  have hsq := norm_sq_line σ t
  have hsq' := norm_sq_shift σ t
  have hnorm : ‖(σ : ℂ) + (t : ℂ) * I‖ ≤
      ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by
    nlinarith [norm_nonneg ((σ : ℂ) + (t : ℂ) * I),
      norm_nonneg (((σ : ℂ) + (t : ℂ) * I) + 1)]
  have hmul := mul_le_mul_of_nonneg_left hnorm
    (norm_nonneg ((σ : ℂ) + (t : ℂ) * I))
  have hσsq : (9 / 16 : ℝ) ≤ σ ^ 2 := by nlinarith
  nlinarith [sq_nonneg t]

lemma numerator (h σ t : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hσ : σ ≤ 2) :
    ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) - 1‖ ≤ 9 := by
  have hp : 0 < 1 + h := by linarith
  have hb : 1 ≤ 1 + h := by linarith
  have hexp : σ + 1 ≤ (3 : ℝ) := by linarith
  have hpow : (1 + h) ^ (σ + 1) ≤ 8 := by
    calc
      (1 + h) ^ (σ + 1) ≤ (1 + h) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb hexp
      _ = (1 + h) ^ (3 : ℕ) := Real.rpow_natCast _ _
      _ ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hp.le (by linarith) _
      _ = 8 := by norm_num
  calc
    ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) - 1‖ ≤
        ‖((1 + h : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = (1 + h) ^ (σ + 1) + 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hp]
      simp
    _ ≤ 9 := by linarith

 theorem main : ArcsZSRoute.KernelDom := by
  intro h σ t hh hh1 hσ hσ2
  have hd := denominator σ t hσ
  have hn := numerator h σ t hh hh1 hσ2
  have hbase : 0 < 1 + t ^ 2 := by positivity
  have hden : 0 < ‖(σ : ℂ) + (t : ℂ) * I‖ *
      ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ := by linarith
  have hdenh : 0 < h * (‖(σ : ℂ) + (t : ℂ) * I‖ *
      ‖((σ : ℂ) + (t : ℂ) * I) + 1‖) := mul_pos hh hden
  rw [ker, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh, mul_assoc]
  apply (div_le_iff₀ hdenh).2
  apply le_trans hn
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hh hbase)).2
  nlinarith [mul_le_mul_of_nonneg_left hd hh.le]

end KernelDom698
