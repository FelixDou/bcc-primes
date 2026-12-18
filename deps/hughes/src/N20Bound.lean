import N20Abel

/-!
# The band estimate from Mertens' first theorem (proof module for n20)

If `|primeLogSum x - log x| ≤ C0` for every real `x ≥ 2`, then for real `c ≥ 1` and
`w ≥ log 2`: `|Vsum c w - log c| ≤ 2 * C0 / w`.
-/

open Real MeasureTheory Finset

namespace MertensV3.Transfer

/-- The estimate on the right side of the Abel identity, for general endpoints `2 ≤ a ≤ b`
with `log a = w`, `log b = c w`. -/
theorem bound_core (C0 : ℝ)
    (hF : ∀ x : ℝ, 2 ≤ x → |MertensV3.primeLogSum x - Real.log x| ≤ C0)
    (a b c w : ℝ) (ha2 : 2 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hw0 : 0 < w)
    (hlogA : Real.log a = w) (hlogB : Real.log b = c * w) :
    |(c * w)⁻¹ * MertensV3.primeLogSum b - w⁻¹ * MertensV3.primeLogSum a
        + (∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
        - Real.log c| ≤ 2 * C0 / w := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hcw0 : 0 < c * w := mul_pos hc0 hw0
  -- continuity and integrability on `[a, b]`
  have hg_cont : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
    fun_prop
  have hh_cont : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    fun_prop
  have hg_int : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Ioc a b) :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh_int : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Ioc a b) :=
    hh_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hgA_int : IntegrableOn
      (fun t : ℝ => t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t) (Set.Ioc a b) := by
    have := integrableOn_mul_sum_Icc cM (m := 0) (by linarith) hg_cont.integrableOn_Icc
    simp only [← primeLogSum_eq_sum_Icc] at this
    exact this.mono_set Set.Ioc_subset_Icc_self
  -- the two evaluations
  have hE1 : ∫ t in Set.Ioc a b, t⁻¹ / Real.log t = Real.log c := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_div_log ha1 hb1, hlogA, hlogB,
      Real.log_mul hc0.ne' hw0.ne']
    ring
  have hE2 : ∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 = w⁻¹ - (c * w)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_div_log_sq ha1 hb1, hlogA, hlogB]
  -- the integral error
  have hI : |(∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
      - Real.log c| ≤ C0 * (w⁻¹ - (c * w)⁻¹) := by
    rw [← hE1, ← MeasureTheory.integral_sub hgA_int hh_int, ← hE2,
      ← MeasureTheory.integral_const_mul, ← Real.norm_eq_abs]
    apply MeasureTheory.norm_integral_le_of_norm_le (MeasureTheory.Integrable.const_mul hg_int C0)
    apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have ht0 : 0 < t := by linarith
    have heq : t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t - t⁻¹ / Real.log t
        = t⁻¹ / Real.log t ^ 2 * (MertensV3.primeLogSum t - Real.log t) := by
      field_simp
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm C0]
    exact mul_le_mul_of_nonneg_left (hF t ht2) (by positivity)
  -- the two boundary terms
  have hX : |(c * w)⁻¹ * (MertensV3.primeLogSum b - c * w)| ≤ (c * w)⁻¹ * C0 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcw0)]
    have := hF b (by linarith)
    rw [hlogB] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hcw0).le
  have hY : |w⁻¹ * (MertensV3.primeLogSum a - w)| ≤ w⁻¹ * C0 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hw0)]
    have := hF a ha2
    rw [hlogA] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hw0).le
  -- assemble
  have hdecomp : (c * w)⁻¹ * MertensV3.primeLogSum b - w⁻¹ * MertensV3.primeLogSum a
        + (∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t) - Real.log c
      = (c * w)⁻¹ * (MertensV3.primeLogSum b - c * w) - w⁻¹ * (MertensV3.primeLogSum a - w)
        + ((∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
          - Real.log c) := by
    field_simp
    ring
  have htot : 2 * C0 / w = (c * w)⁻¹ * C0 + w⁻¹ * C0 + C0 * (w⁻¹ - (c * w)⁻¹) := by
    field_simp
    ring
  rw [hdecomp, htot]
  have hX' := abs_le.mp hX
  have hY' := abs_le.mp hY
  have hI' := abs_le.mp hI
  exact abs_le.mpr ⟨by linarith [hX'.1, hY'.2, hI'.1], by linarith [hX'.2, hY'.1, hI'.2]⟩

/-- The band estimate with the constant `2 * C0`. -/
theorem band_bound (C0 : ℝ)
    (hF : ∀ x : ℝ, 2 ≤ x → |MertensV3.primeLogSum x - Real.log x| ≤ C0)
    (c w : ℝ) (hc : 1 ≤ c) (hw : Real.log 2 ≤ w) :
    |Band.Vsum c w - Real.log c| ≤ 2 * C0 / w := by
  have hw0 : 0 < w := lt_of_lt_of_le (Real.log_pos one_lt_two) hw
  have ha2 : (2 : ℝ) ≤ Real.exp w := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp w := Real.exp_le_exp.mpr hw
  have hab : Real.exp w ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith)
  rw [abel_band c w hc hw0]
  exact bound_core C0 hF (Real.exp w) (Real.exp (c * w)) c w ha2 hab hc hw0
    (Real.log_exp w) (Real.log_exp (c * w))

end MertensV3.Transfer
