import RoughPlan

open Finset
namespace LogBound932

lemma sum_eq_zero_below_two (t : ℝ) (ht : t < 2) :
    (∑ n ∈ Icc 1 ⌊t⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) = 0 := by
  apply sum_eq_zero
  intro n hn
  have hf : ⌊t⌋₊ < 2 := (Nat.floor_lt' (by norm_num : (2 : ℕ) ≠ 0)).2 ht
  have hn1 : n = 1 := by have := mem_Icc.mp hn; omega
  simp [hn1]

/-- A uniform bound for every real cutoff, using only the frozen rate statement. -/
theorem main (hr : RoughPlan.MuLogOverN) : RoughPlan.LogBound := by
  intro hp
  obtain ⟨C, hC⟩ := hr.2 hp 1 zero_lt_one
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(max C 0) * (Real.log 2)⁻¹ + 1, fun t => ?_⟩
  by_cases ht : 2 ≤ t
  · have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    have hlogpos : 0 < Real.log t := hl2.trans_le hlog
    have hinv : (Real.log t)⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hl2 hlog
    have hrate := hC t ht
    rw [Real.rpow_neg_one] at hrate
    have hbound : |(∑ n ∈ Icc 1 ⌊t⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) + 1| ≤
        (max C 0) * (Real.log 2)⁻¹ :=
      hrate.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_nonneg.mpr hlogpos.le)).trans
        (mul_le_mul_of_nonneg_left hinv (le_max_right C 0)))
    have htri := abs_sub ((∑ n ∈ Icc 1 ⌊t⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) + 1) (1 : ℝ)
    simp only [add_sub_cancel_right, abs_one] at htri
    exact htri.trans (add_le_add hbound (le_refl (1 : ℝ)))
  · rw [sum_eq_zero_below_two t (lt_of_not_ge ht), abs_zero]
    positivity

end LogBound932
