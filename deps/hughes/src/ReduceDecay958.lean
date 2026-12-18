import CofPlan

namespace ReduceDecay958
open Filter Real

theorem eventual_exp_rpow_le (k b D : ℝ) (hk : 0 < k) (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, exp (-b * t ^ k) ≤ t ^ (-D) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D / k) b hb).comp
    (tendsto_rpow_atTop hk)
  have he : ∀ᶠ t : ℝ in atTop, (t ^ k) ^ (D / k) * exp (-b * t ^ k) < 1 :=
    h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with t he ht
  rw [← Real.rpow_mul ht.le, show k * (D / k) = D by field_simp] at he
  have hpow : t ^ D * t ^ (-D) = 1 := by rw [← Real.rpow_add ht]; simp
  calc
    exp (-b * t ^ k) = (t ^ D * t ^ (-D)) * exp (-b * t ^ k) := by rw [hpow, one_mul]
    _ = (t ^ D * exp (-b * t ^ k)) * t ^ (-D) := by ring
    _ ≤ 1 * t ^ (-D) := mul_le_mul_of_nonneg_right he.le (Real.rpow_nonneg ht.le _)
    _ = t ^ (-D) := one_mul _

theorem smooth_power (x k : ℝ) (hx : 1 < x) :
    (x ^ (1 / 100 : ℝ)) ^ (-(1 / log (exp (log x ^ (1 - k))))) =
      exp (-(1 / 100 : ℝ) * log x ^ k) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := Real.log_pos hx
  have hp : log x ^ (1 - k) * log x ^ k = log x := by
    rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_one]
  rw [log_exp, ← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]
  congr 1
  have hz : log x ^ (1 - k) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  apply (mul_right_cancel₀ hz)
  calc
    log x * ((1 / 100 : ℝ) * -(1 / log x ^ (1 - k))) * log x ^ (1 - k) =
      -log x / 100 := by field_simp
    _ = (-(1 / 100 : ℝ) * log x ^ k) * log x ^ (1 - k) := by rw [mul_assoc, mul_comm (log x ^ k), hp]; ring

end ReduceDecay958
