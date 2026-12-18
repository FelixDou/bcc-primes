import Price380

open Finset

namespace MertensV3

lemma log_factorial_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hf := Nat.mem_primeFactors.mp (show p ∈ n.factorial.primeFactors from hp)
    exact Nat.mem_primesLE.mpr ⟨hf.1.dvd_factorial.mp hf.2.1, hf.1⟩
  · intro p hp
    simp

lemma correction_split (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / ((p : ℝ) - 1) * Real.log p =
      (n : ℝ) * (Real.log p / p) +
        (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  field_simp
  <;> ring

theorem legendreComparison_of (hcorr : CorrectionPins) : LegendreComparison := by
  refine ⟨hcorr, fun n => ?_⟩
  have hsum := log_factorial_primes n
  have ha : primeLogSum (n : ℝ) = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p := by
    simp [primeLogSum]
  have ht : Chebyshev.theta (n : ℝ) = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) :=
    Chebyshev.theta_eq_sum_primesLE_log n
  constructor
  · rw [ha, ht, hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have h := mul_le_mul_of_nonneg_right (exponent_lower n p hprime) hlog
    convert h using 1 <;> ring
  · rw [hsum, ha, primeCorrection, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc
      (n.factorial.factorization p : ℝ) * Real.log p ≤
          (n : ℝ) / ((p : ℝ) - 1) * Real.log p :=
        mul_le_mul_of_nonneg_right (exponent_upper n p hprime) hlog
      _ = _ := correction_split n p hprime

end MertensV3
