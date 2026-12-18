import MainM3
open Filter Topology
namespace M3Proof

/-- Exponential decay in L^(1/10) beats any fixed real power. -/
theorem stretched_exp (s b : ℝ) (hb : 0 < b) :
    Tendsto (fun L : ℝ => L ^ s * Real.exp (-b * L ^ (1 / 10 : ℝ)))
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * s) b hb).comp
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ)))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  dsimp
  rw [← Real.rpow_mul hL]
  congr 2
  ring

/-- The exact floor denominator dominates the corresponding real power. -/
theorem floor_power (L : ℝ) (hL : 0 ≤ L) (K : ℕ) :
    L ^ ((0.01 : ℝ) * K) ≤ (((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K := by
  rw [Real.rpow_mul_natCast hL]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hL _) (Nat.lt_floor_add_one _).le _

/-- At L>=4 the exact ceiling is positive and at most L^(1/2). -/
theorem ceil_bounds (L : ℝ) (hL : 4 ≤ L) :
    1 ≤ ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ ∧
      (⌈L ^ (1 / 2 : ℝ) / 2⌉₊ : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
  have hLp : 0 < L := by linarith
  have hroot : 2 ≤ L ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4) hL
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      convert Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℕ) ≠ 0) using 1 <;> norm_num
    rwa [h4] at h
  constructor
  · exact Nat.ceil_pos.mpr (by positivity)
  · have h := Nat.ceil_lt_add_one (show 0 ≤ L ^ (1 / 2 : ℝ) / 2 by positivity)
    linarith

/-- The floor/ceiling part of M3(a), under the weaker K>=50 margin. -/
theorem ratio_le_one (L : ℝ) (hL : 4 ≤ L) (K : ℕ) (hK : (50 : ℝ) ≤ K) :
    (⌈L ^ (1 / 2 : ℝ) / 2⌉₊ : ℝ) *
      ((((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K)⁻¹ ≤ 1 := by
  have hL0 : 0 ≤ L := by linarith
  have hden : 0 < (((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K := by positivity
  have hpow : L ^ (1 / 2 : ℝ) ≤ L ^ ((0.01 : ℝ) * K) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [← div_eq_mul_inv, div_le_one hden]
  exact (ceil_bounds L hL).2.trans (hpow.trans (floor_power L hL0 K))

end M3Proof
