import MsPlan

namespace MellinWork721
open Filter Asymptotics
open scoped Topology

/-- A logarithmic stretched exponential absorbs every prescribed logarithmic power. -/
theorem eventual_rankin_decay (κ c A F : ℝ) (hκ : 0 < κ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      F * Real.log x * Real.exp (-(c * Real.log x ^ κ)) ≤ Real.log x ^ (-A) := by
  let G := max F 0 + 1
  have hG : 0 < G := by dsimp [G]; positivity
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop hc (-(A + 1) / κ)).comp_tendsto
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop)
  have hbound := hsmall.bound (one_div_pos.mpr hG)
  filter_upwards [hbound, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with x hx hlog
  have heq : (Real.log x ^ κ) ^ (-(A + 1) / κ) = Real.log x ^ (-(A + 1)) := by
    rw [← Real.rpow_mul hlog.le]
    congr 1
    field_simp
  simp only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos
      (Real.rpow_pos_of_pos hlog κ) _)] at hx
  rw [heq] at hx
  have hF : F ≤ G := by dsimp [G]; linarith [le_max_left F 0]
  calc
    _ ≤ G * Real.log x * Real.exp (-(c * Real.log x ^ κ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hlog.le)
        (Real.exp_pos _).le
    _ ≤ G * Real.log x * ((1 / G) * Real.log x ^ (-(A + 1))) := by
      exact mul_le_mul_of_nonneg_left (by simpa [neg_mul] using hx) (by positivity)
    _ = Real.log x * Real.log x ^ (-(A + 1)) := by field_simp
    _ = Real.log x ^ (-A) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add hlog]
      congr 1
      ring

end MellinWork721
