import MvPlan

namespace MVptsProof666
open MeasureTheory ArcsMV

/-- Every term in the frozen polynomial has a nonzero natural base. -/
theorem continuous_dpoly (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) := by
  unfold dpoly
  apply continuous_finsetSum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega)
  exact continuous_const.mul
    ((Complex.continuous_ofReal.mul continuous_const).const_cpow (Or.inl hn0))

/-- The coefficient vector in Sob has energy at most log(N)^2 times the original. -/
theorem derivative_energy (N : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ‖a n * (Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2) ≤
      (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_natCast_nonneg n), one_mul, mul_pow]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg N)).2
          (Real.log_le_log hn0 hnN')) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Integral Cauchy-Schwarz on an arbitrary finite interval. -/
theorem cauchy_interval (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (A B : ℝ) (hAB : A ≤ B) :
    (∫ t in A..B, ‖F t‖ * ‖G t‖) ≤
      Real.sqrt (∫ t in A..B, ‖F t‖ ^ 2) *
      Real.sqrt (∫ t in A..B, ‖G t‖ ^ 2) := by
  have hf : MemLp (fun t => ‖F t‖) 2 (volume.restrict (Set.Ioc A B)) := by
    apply (memLp_two_iff_integrable_sq hF.norm.aestronglyMeasurable).2
    exact (hF.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg : MemLp (fun t => ‖G t‖) 2 (volume.restrict (Set.Ioc A B)) := by
    apply (memLp_two_iff_integrable_sq hG.norm.aestronglyMeasurable).2
    exact (hG.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall (fun t => norm_nonneg (F t)))
    (Filter.Eventually.of_forall (fun t => norm_nonneg (G t)))
    (by simpa using hf) (by simpa using hg)
  simpa only [intervalIntegral.integral_of_le hAB, Real.rpow_two,
    ← Real.sqrt_eq_rpow] using h

/-- This square-root calculation does not divide by L, so it includes L=0. -/
theorem sqrt_product_bound (X Y C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hX : X ≤ C) (hY : Y ≤ L ^ 2 * C) :
    Real.sqrt X * Real.sqrt Y ≤ L * C := by
  calc
    _ ≤ Real.sqrt C * Real.sqrt (L ^ 2 * C) :=
      mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = L * C := by
      rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
      calc
        Real.sqrt C * (L * Real.sqrt C) = L * (Real.sqrt C * Real.sqrt C) := by ring
        _ = L * C := by rw [Real.mul_self_sqrt hC]

end MVptsProof666
