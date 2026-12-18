import TotientLower890

namespace Price890

lemma totientKernel_le (n : ℕ) :
    totientKernel n ≤ 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  by_cases hn : n = 0
  · simp [hn, totientKernel]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpR : (0 : ℝ) < (n.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsq : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by
    exact_mod_cast totient_square_lower n
  have hroot : Real.sqrt (n : ℝ) ≤ 2 * (n.totient : ℝ) := by
    nlinarith [Real.sq_sqrt hnR.le, Real.sqrt_nonneg (n : ℝ)]
  have hmu : (ArithmeticFunction.moebius n : ℝ) ^ (2 : ℕ) ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  have he : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hnR _ _).symm
      _ = _ := by norm_num
  calc
    totientKernel n ≤ 1 / ((n : ℝ) * n.totient) := by
      exact div_le_div_of_nonneg_right hmu (by positivity)
    _ ≤ 2 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hroot hnR.le
    _ = _ := by rw [he]; ring

lemma totientKernel_summable : Summable totientKernel := by
  have hs : Summable (fun n : ℕ => 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  exact Summable.of_nonneg_of_le totientKernel_nonneg totientKernel_le hs

theorem totientLog_of_identity (hconv : TotientConvolution) : TypeIPlan.TotientLog :=
  totientLog_of_summable_convolution hconv totientKernel_summable

end Price890
