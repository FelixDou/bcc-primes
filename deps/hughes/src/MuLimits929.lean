import RoughPlan
open Finset Filter
namespace MuLimits929

lemma exists_limit (s : ℕ → ℝ) (C : ℝ)
    (hc : ∀ n m : ℕ, 2 ≤ n → n ≤ m → |s m - s n| ≤ C * (Real.log (n : ℝ))⁻¹) :
    ∃ L : ℝ, Tendsto s atTop (nhds L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hz : Tendsto (fun n : ℕ => C * (Real.log (n : ℝ))⁻¹) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hz).2 ε hε)
  refine ⟨max N 2, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hc _ _ (le_max_right _ _) hn).trans_lt (hN _ (le_max_left _ _))

lemma limits (hc : RoughPlan.MuCauchy) (hp : ArcsMS.MuPNT) :
    (∃ L : ℝ, Tendsto (fun K : ℕ => ∑ n ∈ Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) atTop (nhds L)) ∧
    (∃ L : ℝ, Tendsto (fun K : ℕ => ∑ n ∈ Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) atTop (nhds L)) := by
  obtain ⟨C, hC⟩ := hc.2 hp 1 zero_lt_one
  constructor
  · apply exists_limit _ C
    intro n m hn hnm
    simpa only [Nat.floor_natCast, Real.rpow_neg_one] using
      (hC n m (by exact_mod_cast hn) (by exact_mod_cast hnm)).1
  · apply exists_limit _ C
    intro n m hn hnm
    simpa only [Nat.floor_natCast, Real.rpow_neg_one] using
      (hC n m (by exact_mod_cast hn) (by exact_mod_cast hnm)).2
end MuLimits929
