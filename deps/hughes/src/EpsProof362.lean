import MainM2Eps

namespace M2Proof362

theorem eps : MainM2.Eps := by
  constructor
  · refine ⟨by simp, by simp, by simp, ?_, by simp, by simp,
      by norm_num, ?_, ?_, by norm_num, by norm_num,
      Real.rpow_natCast, by norm_num, by norm_num, by norm_num,
      by norm_num [Real.rpow_neg_one]⟩
    · intro x hx
      exact Real.zero_rpow hx
    · intro J K
      positivity
    · intro R hR
      have hRp : 0 < R := by omega
      have he : 0 < (1 : ℝ) / (2 * R) := by positivity
      exact ⟨he, Real.zero_rpow (ne_of_gt he), zero_pow (by omega)⟩
  · intro K C hK hC L f J R hL hKL hR hq hf
    have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hKn : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hH : 0 ≤ (K : ℝ) ^ K := pow_nonneg hKn _
    have hb : ((K * R : ℕ) : ℝ) ^ K ≤ (K : ℝ) ^ K * L ^ (C * K) := by
      rw [Nat.cast_mul, mul_pow, Real.rpow_mul_natCast hLp.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR K) hH
    have hfirst : ((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ (K : ℝ) := by
      rw [Nat.cast_mul, mul_assoc]
      simpa using mul_le_mul_of_nonneg_left hq hKn
    have hroot : (K : ℝ) ^ K ≤ L ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (pow_nonneg hH 4) hKL (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast_mul hH] at h
      norm_num at h
      exact h
    have hfneg : f ^ (-(1 / 4 : ℝ)) ≤ L ^ ((4 * C * K + 1) * (-(1 / 4 : ℝ))) := by
      rw [Real.rpow_mul hLp.le]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLp _) hf (by norm_num)
    have hsecond : ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      calc
        _ ≤ ((K : ℝ) ^ K * L ^ (C * K)) * L ^ ((4 * C * K + 1) * (-(1 / 4 : ℝ))) :=
          mul_le_mul hb hfneg (Real.rpow_nonneg (by linarith [Real.rpow_pos_of_pos hLp (4 * C * K + 1)]) _) (by positivity)
        _ = (K : ℝ) ^ K * L ^ (-(1 / 4 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hLp]
          congr 2
          ring
        _ ≤ 1 := by
          rw [Real.rpow_neg hLp.le]
          change (K : ℝ) ^ K / L ^ (1 / 4 : ℝ) ≤ 1
          exact (div_le_one (Real.rpow_pos_of_pos hLp _)).mpr hroot
    exact add_le_add hfirst hsecond

end M2Proof362
