import ZsPlan

/-!
# Proof of `ArcsZSPlan.FordOne` (node n19, stage "Non-vacuity"), unit.

Fresh namespace `ArcsFordOne701`. Imports the frozen `ZsPlan` by name and restates nothing.
`ZetaRight` (constant `5`) is the hypothesis inside the frozen statement itself, so no other node is used.

Arithmetic: with `ℓ = log t`, `3 ≤ t ≤ e^1000` gives `1 ≤ ℓ ≤ 1000` (`e < 3`).
* `log (t + 2) ≤ log (5t/3) = ℓ + log (5/3) ≤ ℓ + 2/3` (as `t + 2 ≤ 5t/3` for `t ≥ 3`, and `log x ≤ x - 1`).
* `ℓ = ℓ^{1/3} ℓ^{2/3} ≤ 10 ℓ^{2/3}` (as `ℓ^{1/3} ≤ 10` iff `ℓ ≤ 1000`), and `1 ≤ ℓ^{2/3}`.
So `5 log (t + 2) ≤ 5ℓ + 10/3 ≤ 50 ℓ^{2/3} + (10/3) ℓ^{2/3} ≤ 76.2 ℓ^{2/3}`.
-/

namespace ArcsFordOne701

open ArcsMV ArcsZS ArcsZSPlan

/-- `log (t + 2) ≤ log t + 2/3` for `t ≥ 3`. -/
theorem log_add_two_le (t : ℝ) (ht : 3 ≤ t) : Real.log (t + 2) ≤ Real.log t + 2 / 3 := by
  have ht0 : 0 < t := by linarith
  have h53 : Real.log (5 / 3 : ℝ) ≤ 2 / 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 3 by norm_num)
    linarith
  have hle : t + 2 ≤ t * (5 / 3) := by linarith
  have h1 : Real.log (t + 2) ≤ Real.log (t * (5 / 3)) :=
    Real.log_le_log (by linarith) hle
  rw [Real.log_mul (ne_of_gt ht0) (by norm_num)] at h1
  linarith

/-- `ℓ ≤ 10 ℓ^{2/3}` for `0 ≤ ℓ ≤ 1000`. -/
theorem le_ten_rpow (l : ℝ) (hl0 : 0 ≤ l) (hl : l ≤ 1000) : l ≤ 10 * l ^ (2 / 3 : ℝ) := by
  rcases eq_or_lt_of_le hl0 with h | hpos
  · subst h
    simp
  · have hsplit : l = l ^ (1 / 3 : ℝ) * l ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hpos]
      norm_num
    have hcube : (l ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = l := by
      have := Real.rpow_inv_natCast_pow (x := l) (n := 3) hl0 (by norm_num)
      simpa [one_div] using this
    have hcbrt : l ^ (1 / 3 : ℝ) ≤ 10 := by
      by_contra hcon'
      have hcon : 10 < l ^ (1 / 3 : ℝ) := not_le.mp hcon'
      have h10 : (10 : ℝ) ^ (3 : ℕ) < (l ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
      rw [hcube] at h10
      norm_num at h10
      linarith
    have hnn : 0 ≤ l ^ (2 / 3 : ℝ) := Real.rpow_nonneg hl0 _
    calc l = l ^ (1 / 3 : ℝ) * l ^ (2 / 3 : ℝ) := hsplit
      _ ≤ 10 * l ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right hcbrt hnn

/-- The real inequality: `5 log (t + 2) ≤ 76.2 (log t)^{2/3}` for `3 ≤ t ≤ e^1000`. -/
theorem key (t : ℝ) (ht : 3 ≤ t) (hte : t ≤ Real.exp 1000) :
    5 * Real.log (t + 2) ≤ 76.2 * Real.log t ^ (2 / 3 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hl1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht0]
    linarith [Real.exp_one_lt_three]
  have hl1000 : Real.log t ≤ 1000 := by
    calc Real.log t ≤ Real.log (Real.exp 1000) := Real.log_le_log ht0 hte
      _ = 1000 := Real.log_exp 1000
  have hA := log_add_two_le t ht
  have hB := le_ten_rpow (Real.log t) (by linarith) hl1000
  have hC : 1 ≤ Real.log t ^ (2 / 3 : ℝ) := Real.one_le_rpow hl1 (by norm_num)
  have h762 : (76.2 : ℝ) = 381 / 5 := by norm_num
  rw [h762]
  nlinarith

theorem main : ArcsZSPlan.FordOne := by
  intro hZR t ht hte
  have hz := hZR 1 t le_rfl (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [abs_of_nonneg (by linarith)] at hz
  rw [sub_self, Real.zero_rpow (by norm_num), mul_zero, Real.rpow_zero, mul_one]
  exact le_trans hz (key t ht hte)

end ArcsFordOne701
