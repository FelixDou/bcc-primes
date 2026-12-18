import MertensV3TransferDefs

/-!
# Abel summation for the band sum (proof module for n20, MertensV3.PartialSummation)

For real `c ≥ 1` and `w > 0`, with `a = exp w`, `b = exp (c * w)` and `A = primeLogSum`,
`Vsum c w = (c w)⁻¹ A(b) - w⁻¹ A(a) + ∫_{(a, b]} t⁻¹ / (log t)² · A(t) dt`.
-/

open Real MeasureTheory Finset

namespace MertensV3.Transfer

/-- Coefficients: `log k / k` on primes, `0` elsewhere. -/
noncomputable def cM (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0

theorem primeLogSum_eq_sum_Icc (x : ℝ) :
    MertensV3.primeLogSum x = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, cM k := by
  unfold MertensV3.primeLogSum cM
  rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]

theorem vsum_eq_abel_lhs (c w : ℝ) :
    Band.Vsum c w =
      ∑ k ∈ Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊, (Real.log k)⁻¹ * cM k := by
  have ha : (0 : ℝ) ≤ Real.exp w := (Real.exp_pos w).le
  have hset : (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))
      = (Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
      Nat.floor_lt ha]
    tauto
  unfold Band.Vsum
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold cM
  split_ifs with hp
  · have hk : (1 : ℝ) < k := by exact_mod_cast hp.one_lt
    have hl : Real.log k ≠ 0 := (Real.log_pos hk).ne'
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
  · simp

/-- The Abel identity for the band, with the derivative of `(log t)⁻¹` written out. -/
theorem abel_band (c w : ℝ) (hc : 1 ≤ c) (hw : 0 < w) :
    Band.Vsum c w = (c * w)⁻¹ * MertensV3.primeLogSum (Real.exp (c * w))
        - w⁻¹ * MertensV3.primeLogSum (Real.exp w)
        + ∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
            t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t := by
  have ha : (0 : ℝ) ≤ Real.exp w := (Real.exp_pos w).le
  have hab : Real.exp w ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith)
  have h1 : (1 : ℝ) < Real.exp w := Real.one_lt_exp_iff.mpr hw
  have hdiff : ∀ t ∈ Set.Icc (Real.exp w) (Real.exp (c * w)),
      DifferentiableAt ℝ (fun x => (Real.log x)⁻¹) t := by
    intro t ht
    have := ht.1
    exact Real.differentiableAt_inv_log (by linarith) (by linarith) (by linarith)
  have hint : IntegrableOn (deriv (fun x => (Real.log x)⁻¹))
      (Set.Icc (Real.exp w) (Real.exp (c * w))) := by
    rw [Real.deriv_inv_log]
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
    fun_prop
  have key := sum_mul_eq_sub_sub_integral_mul cM (f := fun x => (Real.log x)⁻¹) ha hab hdiff hint
  simp only [Real.deriv_inv_log, Real.log_exp] at key
  rw [vsum_eq_abel_lhs, key, primeLogSum_eq_sum_Icc, primeLogSum_eq_sum_Icc]
  have hneg : (∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
        -t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cM k)
      = -∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
        t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cM k := by
    rw [← MeasureTheory.integral_neg]
    congr 1
    funext t
    ring
  simp only [primeLogSum_eq_sum_Icc]
  rw [hneg]
  ring

end MertensV3.Transfer
