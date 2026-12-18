import Mathlib

namespace M2Scalar362

lemma krpow_le (K R : ℕ) (L C : ℝ) (hL : 0 ≤ L) (hR : (R : ℝ) ≤ L ^ C) :
    ((K * R : ℕ) : ℝ) ^ K ≤ (K : ℝ) ^ K * L ^ (C * K) := by
  rw [Nat.cast_mul, mul_pow, Real.rpow_mul_natCast hL]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR K) (by positivity)

lemma transfer (f Y c : ℝ) (hf : 0 < f) (hY : 0 ≤ Y) (hc : 0 < c)
    (hfc : f ≤ c * Y) : Y ^ (-(1 / 20 : ℝ)) ≤ c ^ (1 / 20 : ℝ) * f ^ (-(1 / 20 : ℝ)) := by
  have hn := Real.rpow_le_rpow_of_nonpos hf hfc (by norm_num : -(1 / 20 : ℝ) ≤ 0)
  have he : c ^ (1 / 20 : ℝ) * (c * Y) ^ (-(1 / 20 : ℝ)) = Y ^ (-(1 / 20 : ℝ)) := by
    rw [Real.mul_rpow hc.le hY, ← mul_assoc, ← Real.rpow_add hc]
    norm_num
  rw [← he]
  exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hc.le _)

lemma log2_mul_small (Y : ℝ) (hY : 1 ≤ Y) :
    Real.log (2 * Y) ≤ 40 * Y ^ (1 / 20 : ℝ) := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have h1 := Real.one_le_rpow hY (by norm_num : (0 : ℝ) ≤ 1 / 20)
  have hlog := Real.log_le_rpow_div hYp.le (by norm_num : (0 : ℝ) < 1 / 20)
  have htwo := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  rw [Real.log_mul (by norm_num) (ne_of_gt hYp)]
  norm_num at hlog
  linarith

lemma sqrt_add_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

lemma sqrt_rpow (x t : ℝ) (hx : 0 ≤ x) : Real.sqrt (x ^ t) = x ^ (t / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

end M2Scalar362
