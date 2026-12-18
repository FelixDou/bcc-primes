import ZsPlan

open Set MeasureTheory
open scoped Interval

namespace ZsSmall688

noncomputable def phase (u x : ℝ) : ℂ := (x : ℂ) ^ ((u : ℂ) * Complex.I)

lemma norm_phase (u : ℝ) {x : ℝ} (hx : 0 < x) : ‖phase u x‖ = 1 := by
  rw [phase, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma hasDerivAt_phase (u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phase u) (((u : ℂ) * Complex.I) * (x : ℂ) ^ ((u : ℂ) * Complex.I - 1)) x := by
  by_cases hu : u = 0
  · subst u
    change HasDerivAt (fun y : ℝ => (y : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)) _ x
    simpa using (hasDerivAt_const x (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const (ne_of_gt hx) (mul_ne_zero (by exact_mod_cast hu) Complex.I_ne_zero)

lemma continuousOn_phase (u : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (phase u) (Icc a b) := by
  intro x hx
  exact ((hasDerivAt_phase u (lt_of_lt_of_le ha hx.1)).continuousAt).continuousWithinAt

lemma integrable_phase (u : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (phase u) volume a b := by
  exact (continuousOn_phase u ha).intervalIntegrable_of_Icc hab

lemma norm_phase_derivative (u : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖((u : ℂ) * Complex.I) * (x : ℂ) ^ ((u : ℂ) * Complex.I - 1)‖ = |u| / x := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [Complex.mul_re, Real.rpow_neg_one, div_eq_mul_inv]

lemma phase_lipschitz (u : ℝ) {N a b : ℝ} (hN : 0 < N) (hNa : N ≤ a) (hab : a ≤ b) :
    ‖phase u b - phase u a‖ ≤ (|u| / N) * (b - a) := by
  apply norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun x => ((u : ℂ) * Complex.I) * (x : ℂ) ^ ((u : ℂ) * Complex.I - 1))
    (a := a) (b := b) ?_ ?_ b (right_mem_Icc.mpr hab)
  · intro x hx
    exact (hasDerivAt_phase u (lt_of_lt_of_le hN (hNa.trans hx.1))).hasDerivWithinAt
  · intro x hx
    rw [norm_phase_derivative u (lt_of_lt_of_le hN (hNa.trans hx.1))]
    exact div_le_div_of_nonneg_left (abs_nonneg u) hN (hNa.trans hx.1)

lemma norm_integral_phase (u : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, phase u x‖ ≤ b - a := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := 1) (f := phase u) (by
      intro x hx
      rw [uIoc_of_le hab] at hx
      exact (norm_phase u (lt_of_lt_of_le ha (le_of_lt hx.1))).le)
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h

lemma cell_error (u : ℝ) {N : ℝ} (hN : 0 < N) {n : ℕ} (hn : N ≤ (n : ℝ)) :
    ‖phase u n - ∫ x in (n : ℝ)..(n + 1 : ℝ), phase u x‖ ≤ |u| / N := by
  have hn0 : 0 < (n : ℝ) := hN.trans_le hn
  have hi := integrable_phase u hn0 (show (n : ℝ) ≤ n + 1 by linarith)
  have heq : phase u n - (∫ x in (n : ℝ)..(n + 1 : ℝ), phase u x) =
      ∫ x in (n : ℝ)..(n + 1 : ℝ), (phase u n - phase u x) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) hi]
    simp
  rw [heq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (n : ℝ)) (b := (n + 1 : ℝ)) (C := |u| / N)
    (f := fun x => phase u n - phase u x) (by
      intro x hx
      rw [uIoc_of_le (by linarith : (n : ℝ) ≤ n + 1)] at hx
      rw [norm_sub_rev]
      exact (phase_lipschitz u hN hn (le_of_lt hx.1)).trans
        (mul_le_of_le_one_right (div_nonneg (abs_nonneg u) hN.le) (by linarith [hx.2])))
  simpa using h

end ZsSmall688
