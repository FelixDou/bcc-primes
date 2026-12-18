import MainM2Power

namespace M2Proof362

theorem power : MainM2.Power := by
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
  · intro P R M hP hR hM
    have hr : (0 : ℝ) < 2 * R := by exact_mod_cast (show 0 < 2 * R by omega)
    calc
      ‖M‖ ^ ((1 : ℝ) / (2 * R)) ≤ (P ^ (2 * R)) ^ ((1 : ℝ) / (2 * R)) :=
        Real.rpow_le_rpow (norm_nonneg _) hM (le_of_lt (one_div_pos.mpr hr))
      _ = P := by
        rw [← Real.rpow_natCast_mul hP]
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        rw [mul_one_div_cancel (ne_of_gt hr), Real.rpow_one]

end M2Proof362
