import MellinRankinReduction721

namespace MellinWork721
open Finset

/-- Finite smooth moments are bounded by the corresponding finite Euler product.
No global summability at the negative exponent is assumed. -/
theorem smooth_moment_le_product (Y s : ℝ) (hs : s < 0) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y), (n : ℝ) ^ s) ≤
      ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (p : ℝ) ^ s)⁻¹ := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ s
      map_one' := by simp
      map_mul' := by
        intro m n
        exact (by rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]) }
  let P : Finset ℕ := Nat.primesLE ⌊Y⌋₊
  have hgeo : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ s‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) s)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hs
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hgeo P).2
  have hPfilter : P.filter Nat.Prime = P := filter_eq_self.mpr
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  rw [hPfilter] at H
  have Hnat : HasSum ((Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s))
      (∏ p ∈ P, (1 - (p : ℝ) ^ s)⁻¹) := by
    exact hasSum_subtype_iff_indicator.mp H
  let U : Finset ℕ := (Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y)
  have hU : ∀ n ∈ U, n ∈ Nat.factoredNumbers P := by
    intro n hn
    obtain ⟨hnbase, hnsmooth⟩ := mem_filter.mp hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (Nat.ne_of_gt (mem_Icc.mp hnbase).1)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hnsmooth p hp), Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∑ n ∈ U, (Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s) n := by
      apply sum_congr rfl
      intro n hn
      rw [Set.indicator_of_mem (hU n hn)]
    _ ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ s)⁻¹ := by
      apply sum_le_hasSum U _ Hnat
      intro n hn
      by_cases hnP : n ∈ Nat.factoredNumbers P
      · rw [Set.indicator_of_mem hnP]
        exact Real.rpow_nonneg (Nat.cast_nonneg n) s
      · rw [Set.indicator_of_notMem hnP]

/-- The exact remaining analytic inequality sufficient to close the frozen Rankin node.
The finite product bound is an explicit unproved premise of this helper. -/
theorem rankin_of_euler_bound (M : ℝ)
    (hEuler : ∀ lam : ℝ, 1 ≤ lam →
      (∏ p ∈ Nat.primesLE ⌊Real.exp lam⌋₊,
        (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹) ≤ M * lam) : ArcsMSPlan.Rankin := by
  apply rankin_of_smooth_moment M
  intro lam hlam N
  have hden : 0 < 16 * lam := by linarith
  have hfrac : 1 / (16 * lam) < 1 := (div_lt_one hden).mpr (by linarith)
  exact (smooth_moment_le_product (Real.exp lam) (-1 + 1 / (16 * lam))
    (by linarith) N).trans (hEuler lam hlam)

end MellinWork721
