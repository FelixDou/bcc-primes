import Mathlib

/-!
unit prototype, module 1: the Chebyshev difference bound.

For every natural `n ≥ 3794948`, `n * log 2 ≤ θ(4n) - θ(n)`.

Inputs (Mathlib 56a00585): `Chebyshev.theta_ge` (lower bound, constant log 2) at `4n`,
`Chebyshev.theta_le_log4_mul_x` (upper bound, constant log 4 = 2 log 2) at `n`,
and `Real.log_le_rpow_div` with exponent 1/4 to absorb `log(4n+1) + 2√(4n) log(4n)`.
-/

namespace HeadBand613

open Real

lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- The error terms of `theta_ge (4n)` are at most `n log 2` once `n ≥ 3794948`. -/
lemma err_le (n : ℕ) (hn : 3794948 ≤ n) :
    Real.log (4 * n + 1) + 2 * √(4 * n) * Real.log (4 * n) ≤ n * Real.log 2 := by
  have hn1 : (3794948 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) ≤ 5 * n := by positivity
  -- v = (5n)^(1/4)
  set v : ℝ := (5 * (n : ℝ)) ^ ((4 : ℕ) : ℝ)⁻¹ with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg hx0 _
  have hv4 : v ^ 4 = 5 * (n : ℝ) := Real.rpow_inv_natCast_pow hx0 (by norm_num)
  have hlogx : Real.log (5 * n) ≤ 4 * v := by
    have h := Real.log_le_rpow_div hx0 (ε := ((4 : ℕ) : ℝ)⁻¹) (by norm_num)
    have h' : (5 * (n : ℝ)) ^ ((4 : ℕ) : ℝ)⁻¹ / ((4 : ℕ) : ℝ)⁻¹ = 4 * v := by
      rw [hv, div_inv_eq_mul]
      push_cast
      ring
    linarith
  -- v ≥ 66 since v^4 = 5n ≥ 18974740 > 66^4
  have hv66 : (66 : ℝ) ≤ v := by
    by_contra h
    push Not at h
    have h4 : v ^ 4 < (66 : ℝ) ^ 4 := pow_lt_pow_left₀ h hv0 (by norm_num)
    rw [hv4] at h4
    norm_num at h4
    linarith
  have hlog1 : Real.log (4 * n + 1) ≤ Real.log (5 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog2 : Real.log (4 * n) ≤ Real.log (5 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog3 : 0 ≤ Real.log (4 * n) := Real.log_nonneg (by linarith)
  have hsq : √(4 * (n : ℝ)) ≤ v ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul]
    norm_num
    linarith
  have hsq0 : 0 ≤ √(4 * (n : ℝ)) := Real.sqrt_nonneg _
  have hprod : 2 * √(4 * (n : ℝ)) * Real.log (4 * n) ≤ 2 * v ^ 2 * (4 * v) := by
    have := mul_le_mul hsq (hlog2.trans hlogx) hlog3 (by positivity)
    nlinarith
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hv3 : 0 ≤ v ^ 3 := by positivity
  have hmain : 9 * v ^ 3 ≤ v ^ 4 * Real.log 2 / 5 := by
    have h1 : (66 : ℝ) * 0.6931471803 ≤ v * Real.log 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hv3
    nlinarith
  have hsmall : 4 * v ≤ v ^ 3 := by nlinarith
  have hn' : (n : ℝ) = v ^ 4 / 5 := by rw [hv4]; ring
  have hnl : (n : ℝ) * Real.log 2 = v ^ 4 * Real.log 2 / 5 := by rw [hn']; ring
  linarith [hlog1, hlogx, hprod, hmain, hsmall, hnl]

/-- Chebyshev difference bound: `n log 2 ≤ θ(4n) - θ(n)` for `n ≥ 3794948`. -/
theorem cheb_diff (n : ℕ) (hn : 3794948 ≤ n) :
    (n : ℝ) * Real.log 2 ≤ Chebyshev.theta ((4 * n : ℕ) : ℝ) - Chebyshev.theta n := by
  have h1 := Chebyshev.theta_ge (4 * n)
  have h2 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (by positivity)
  have h3 := err_le n hn
  rw [log_four_eq] at h2
  push_cast at h1 ⊢
  nlinarith

end HeadBand613
