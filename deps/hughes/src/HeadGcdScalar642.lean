import HeadPlan602

namespace HeadGcd642
open Real

lemma size_bounds (q cθ θ x M N Y : ℝ) (hq : 0 ≤ q) (hcθ : 0 < cθ)
    (hθ : θ ≤ 1 / 2) (hx : exp (2 + 3 * q + 144 * cθ ^ 2) ≤ x)
    (hY : 0 < Y) (hlogY : log Y ≤ cθ * log x ^ θ)
    (hM : x ^ (1 / 6 : ℝ) ≤ M) (hN : x ^ (1 / 6 : ℝ) ≤ N)
    (hMN : M * N ≤ x ^ (2 : ℝ)) :
    1 ≤ log x ∧ 0 < M ∧ 0 < N ∧ q < M * N ∧ Y ^ 4 ≤ M * N ∧
      0 ≤ log (M * N) ∧ (5 + log (M * N)) ^ 3 ≤ 343 * log x ^ (3 : ℕ) := by
  have hx0 : 0 < x := (exp_pos _).trans_le hx
  have hL : 2 + 3 * q + 144 * cθ ^ 2 ≤ log x := by
    simpa only [log_exp] using log_le_log (exp_pos _) hx
  have hL1 : 1 ≤ log x := by nlinarith [sq_nonneg cθ]
  have hL0 : 0 < log x := by linarith
  have hM0 : 0 < M := (rpow_pos_of_pos hx0 _).trans_le hM
  have hN0 : 0 < N := (rpow_pos_of_pos hx0 _).trans_le hN
  have hprod : exp (log x / 3) ≤ M * N := by
    have hh := mul_le_mul hM hN (le_of_lt (rpow_pos_of_pos hx0 _)) (le_of_lt hM0)
    have hid : x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) = exp (log x / 3) := by
      rw [rpow_def_of_pos hx0, ← exp_add]
      congr 1 <;> ring
    rwa [hid] at hh
  have hqMN : q < M * N := by
    have he := add_one_le_exp (log x / 3)
    have hqL : q ≤ log x / 3 := by nlinarith [sq_nonneg cθ]
    exact (lt_of_le_of_lt hqL (by linarith : log x / 3 < exp (log x / 3))).trans_le hprod
  have hsqrt : 12 * cθ ≤ sqrt (log x) := by
    apply (le_sqrt (by positivity) hL0.le).mpr
    nlinarith
  have hpow : log x ^ θ ≤ sqrt (log x) := by
    exact (rpow_le_rpow_of_exponent_le hL1 hθ).trans_eq (Real.sqrt_eq_rpow _).symm
  have hlog4 : 4 * log Y ≤ log x / 3 := by
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ cθ)
    have hsq := sq_sqrt hL0.le
    have hmul2 := mul_le_mul_of_nonneg_right hsqrt (sqrt_nonneg (log x))
    nlinarith
  have hY4 : Y ^ 4 ≤ M * N := by
    calc
      Y ^ 4 = exp (4 * log Y) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, exp_nat_mul, exp_log hY]
      _ ≤ exp (log x / 3) := exp_le_exp.mpr hlog4
      _ ≤ M * N := hprod
  have hMN1 : 1 ≤ M * N := by
    have he : 1 ≤ exp (log x / 3) := one_le_exp_iff.mpr (by positivity)
    exact he.trans hprod
  have hlogMN0 := log_nonneg hMN1
  have hlogMN : log (M * N) ≤ 2 * log x := by
    have hh := log_le_log (mul_pos hM0 hN0) hMN
    rwa [log_rpow hx0] at hh
  have hcube : (5 + log (M * N)) ^ 3 ≤ 343 * log x ^ (3 : ℕ) := by
    have hb : 5 + log (M * N) ≤ 7 * log x := by linarith
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 5 + log (M * N)) hb 3
    nlinarith [hh]
  exact ⟨hL1, hM0, hN0, hqMN, hY4, hlogMN0, hcube⟩

lemma envelope_bound (L A0 ψm T0 q M N Y Sa Sb : ℝ)
    (hL : 1 ≤ L) (hA : 0 ≤ A0) (hψ : 0 ≤ ψm) (hT : 0 ≤ T0)
    (hq : 0 ≤ q) (hM : 0 ≤ M) (hN : 0 ≤ N) (hY : 0 < Y)
    (hlog : 0 ≤ Real.log (M * N))
    (hcube : (5 + Real.log (M * N)) ^ 3 ≤ 343 * L ^ (3 : ℕ)) :
    (Sa * Sb) ^ 2 * (M * N / Y) * (5 + Real.log (M * N)) ^ 3 *
      (120 + 16 * ψm * (2 * T0 * q + 1) * L ^ (3 * A0)) ≤
    343 * (120 + 16 * ψm * (2 * T0 * q + 1)) * (Sa * Sb) ^ 2 *
      (M * N / Y) * L ^ (3 * A0 + 3) := by
  have hL0 : 0 < L := by linarith
  have hp : 1 ≤ L ^ (3 * A0) := one_le_rpow hL (by positivity)
  have hb : 120 + 16 * ψm * (2 * T0 * q + 1) * L ^ (3 * A0) ≤
      (120 + 16 * ψm * (2 * T0 * q + 1)) * L ^ (3 * A0) := by nlinarith
  have he : L ^ (3 : ℕ) * L ^ (3 * A0) = L ^ (3 * A0 + 3) := by
    rw [show (3 * A0 + 3 : ℝ) = 3 + 3 * A0 by ring, rpow_add hL0]
    norm_num
  calc
    _ ≤ (Sa * Sb) ^ 2 * (M * N / Y) * (343 * L ^ (3 : ℕ)) *
        ((120 + 16 * ψm * (2 * T0 * q + 1)) * L ^ (3 * A0)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hcube (by positivity)
      · exact hb
      · positivity
      · positivity
    _ = _ := by rw [← he]; ring

end HeadGcd642
