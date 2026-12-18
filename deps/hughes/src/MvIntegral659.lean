import MvCore659
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace MV659
noncomputable section
open scoped BigOperators
open Complex ArcsMV

theorem square_integral (N : ℕ) (a : ℕ → ℂ) (A B : ℝ) :
    ((∫ t in A..B, ‖dpoly N a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (a n * (starRingEnd ℂ) (a m)) *
          (∫ t in A..B, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ))) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [square_expansion]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro m hm
      exact intervalIntegral.integral_const_mul _ _
    · intro m hm
      exact (by fun_prop : Continuous (fun t : ℝ =>
        (a n * (starRingEnd ℂ) (a m)) * exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)))).intervalIntegrable A B
  · intro n hn
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro m hm
    fun_prop

def weight (n m : ℕ) : ℝ := if n = m then 0 else 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)|

theorem weight_symm (n m : ℕ) : weight n m = weight m n := by
  simp only [weight, eq_comm, abs_sub_comm]

theorem weight_row (h : ArcsMVPlan.OffDiag) (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    ∑ m ∈ Finset.Icc 1 N, weight n m ≤ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  calc
    _ = ∑ m ∈ (Finset.Icc 1 N).erase n, weight n m :=
      (Finset.sum_erase _ (by simp [weight])).symm
    _ = ∑ m ∈ (Finset.Icc 1 N).erase n, 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
      apply Finset.sum_congr rfl
      intro m hm
      simp [weight, Ne.symm (Finset.mem_erase.mp hm).1]
    _ ≤ _ := h N n hn

theorem schur_sum (s : Finset ℕ) (q : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (C : ℝ)
    (hq : ∀ n ∈ s, 0 ≤ q n) (hw : ∀ n m, w n m = w m n)
    (hr : ∀ n ∈ s, ∑ m ∈ s, w n m ≤ C) :
    ∑ n ∈ s, ∑ m ∈ s, (q n + q m) * w n m ≤ 2 * C * ∑ n ∈ s, q n := by
  have heq : (∑ n ∈ s, ∑ m ∈ s, q m * w n m) = ∑ n ∈ s, q n * ∑ m ∈ s, w n m := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hw m n]
  calc
    _ = (∑ n ∈ s, q n * ∑ m ∈ s, w n m) + (∑ n ∈ s, ∑ m ∈ s, q m * w n m) := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * ∑ n ∈ s, q n * ∑ m ∈ s, w n m := by rw [heq]; ring
    _ ≤ 2 * ∑ n ∈ s, q n * C := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (hr n hn) (hq n hn)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem frequency_ne (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m) :
    Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := by
  intro h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (n : ℝ) = m := (Real.strictMonoOn_log.injOn hn0 hm0) (sub_eq_zero.mp h)
  exact hne (by exact_mod_cast he)

theorem kernel_bound (a : ℕ → ℂ) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (A T : ℝ) :
    ((a n * (starRingEnd ℂ) (a m)) *
      (∫ t in A..A + T, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)))).re ≤
      (if n = m then T * ‖a n‖ ^ 2 else 0) + (‖a n‖ ^ 2 + ‖a m‖ ^ 2) * weight n m := by
  by_cases hnm : n = m
  · subst m
    have hh : (a n).re * (a n).re + (a n).im * (a n).im = ‖a n‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      rfl
    simp only [weight, ite_true, sub_self, Complex.ofReal_zero, zero_mul,
      exp_zero, intervalIntegral.integral_const, add_sub_cancel_left,
      Complex.real_smul, mul_one, Complex.mul_re, map_mul, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_neg, sub_neg_eq_add, mul_zero, add_zero]
    rw [hh]
    exact le_of_eq (mul_comm _ _)
  · have hc := frequency_ne n m hn hm hnm
    have hi := norm_exp_integral (Real.log (n : ℝ) - Real.log (m : ℝ)) A (A + T) hc
    have hq : 2 * ‖a n‖ * ‖a m‖ ≤ ‖a n‖ ^ 2 + ‖a m‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a n‖ - ‖a m‖)]
    simp only [if_neg hnm, zero_add, weight]
    calc
      _ ≤ ‖(a n * (starRingEnd ℂ) (a m)) *
        (∫ t in A..A + T, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)))‖ := re_le_norm _
      _ = (‖a n‖ * ‖a m‖) * ‖∫ t in A..A + T, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ))‖ := by
        simp only [norm_mul, Complex.norm_conj]
      _ ≤ (‖a n‖ * ‖a m‖) * (2 / |Real.log (n : ℝ) - Real.log (m : ℝ)|) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (2 * ‖a n‖ * ‖a m‖) * (1 / |Real.log (n : ℝ) - Real.log (m : ℝ)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (one_div_nonneg.mpr (abs_nonneg _))

theorem mean_value_from_rows (h : ArcsMVPlan.OffDiag) : ArcsMV.MV := by
  intro N a A T hT
  have he := congrArg (fun z : ℂ => Complex.reCLM z) (square_integral N a A (A + T))
  simp only [map_sum, Complex.reCLM_apply, Complex.ofReal_re] at he
  rw [he]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        ((if n = m then T * ‖a n‖ ^ 2 else 0) + (‖a n‖ ^ 2 + ‖a m‖ ^ 2) * weight n m) := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro m hm
      exact kernel_bound a n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1 A T
    _ = T * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (‖a n‖ ^ 2 + ‖a m‖ ^ 2) * weight n m := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      simp [hn]
    _ ≤ T * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
        2 * (2 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
      apply add_le_add_right
      exact schur_sum _ _ _ _ (fun n hn => sq_nonneg _) weight_symm (fun n hn => weight_row h N n hn)
    _ = _ := by ring

end
end MV659
