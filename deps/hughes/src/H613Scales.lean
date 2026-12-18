import H613OldScale
namespace HeadV613
set_option maxHeartbeats 800000

lemma large_scalar (t : ℕ) (ht : 10^30 ≤ t) :
    16 ≤ vw t 0 ∧
    (vl t)^(1-(1/10 : ℝ)) ≤ vl t/2 ∧
    (vl t)^(3/10 : ℝ) ≤ vl t/2 ∧
    5*Real.log 2+(vl t)^(3/10 : ℝ) ≤ vl t := by
  let J : ℝ := (t^2 : ℕ)
  have htr : (10^30 : ℝ) ≤ t := by exact_mod_cast ht
  have hj : 10 ≤ J := by dsimp [J]; push_cast; nlinarith only [htr]
  have hj0 : 0 ≤ J := by linarith
  have hj1 : 1 ≤ J := by linarith
  have h9 : (vl t)^(1-(1/10 : ℝ)) = J^9 := by
    change (J^10)^(1-(1/10 : ℝ)) = J^9
    rw [← Real.rpow_natCast_mul hj0]
    norm_num
  have h3 : (vl t)^(3/10 : ℝ) = J^3 := vl_cube t
  have h39 : J^3 ≤ J^9 := pow_le_pow_right₀ hj1 (by decide)
  have h9pos : 1 ≤ J^9 := one_le_pow₀ hj1
  have h9big : 10 ≤ J^9 := hj.trans (le_self_pow₀ hj1 (by decide))
  have h910 : 2*J^9 ≤ J^10 := by
    have hm := mul_le_mul_of_nonneg_right (show 2 ≤ J by linarith) (pow_nonneg hj0 9)
    calc
      2*J^9 ≤ J*J^9 := hm
      _ = J^10 := by ring
  have hlog : Real.log 2 ≤ 1 := le_of_lt (by linarith [Real.log_two_lt_d9])
  refine ⟨?_,?_,?_,?_⟩
  · have hlo : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    simp only [vw,ve,Fin.val_zero,pow_zero,mul_one]
    change 16 ≤ ((t^2+22 : ℕ) : ℝ)*Real.log 2
    have he : (32 : ℝ) ≤ ((t^2+22 : ℕ) : ℝ) := by
      have hj' : (10 : ℝ) ≤ (t : ℝ)^2 := by simpa [J] using hj
      push_cast
      linarith
    nlinarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (t^2+22)),he]
  · rw [h9]; change J^9 ≤ J^10/2; linarith
  · rw [h3]; change J^3 ≤ J^10/2; linarith
  · rw [h3]; change 5*Real.log 2+J^3 ≤ J^10; linarith

lemma vw_lower (t : ℕ) (ht : 10^30 ≤ t) (i : Fin 21) : 16 ≤ vw t i := by
  have h0 := (large_scalar t ht).1
  have he : ve t 0 ≤ ve t i := by
    simp only [ve,Fin.val_zero,pow_zero,mul_one]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have her : (ve t 0 : ℝ) ≤ ve t i := by exact_mod_cast he
  exact h0.trans (mul_le_mul_of_nonneg_right her (Real.log_nonneg (by norm_num)))

end HeadV613
