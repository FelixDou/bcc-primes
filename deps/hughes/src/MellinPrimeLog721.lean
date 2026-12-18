import MsPlan

/-! Adapted from the lower half of Mertens n17 (Price380,
Legendre380), as authorized by the lead's unit continuation note.
Fresh names and namespace; no old frozen object is redefined. -/

namespace MellinWork721
open Finset

lemma factorial_exponent_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
  have hterm : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem)
  have hdiv : n < (n / p + 1) * p := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (n : ℝ) < ((n / p : ℕ) + 1 : ℝ) * p := by exact_mod_cast hdiv
  have hr' : (n : ℝ) / p < (n / p : ℕ) + 1 := (div_lt_iff₀ hpR).2 hr
  have ht : ((n / p : ℕ) : ℝ) ≤ n.factorial.factorization p := by exact_mod_cast hterm
  linarith

lemma factorial_log_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hf := Nat.mem_primeFactors.mp (show p ∈ n.factorial.primeFactors from hp)
    exact Nat.mem_primesLE.mpr ⟨hf.1.dvd_factorial.mp hf.2.1, hf.1⟩
  · intro p hp
    simp

theorem prime_log_sum_nat_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) ≤ Real.log n + Real.log 4 := by
  have hlow : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) -
      Chebyshev.theta n ≤ Real.log (n.factorial : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, factorial_log_primes, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hp' := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
    have h := mul_le_mul_of_nonneg_right (factorial_exponent_lower n p hp') hlog
    convert h using 1 <;> ring
  have hfac : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.factorial_le_pow n
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hupper : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) ≤
      (n : ℝ) * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left hupper hpos

theorem prime_log_sum_exp_le (lam : ℝ) (hlam : 1 ≤ lam) :
    (∑ p ∈ Nat.primesLE ⌊Real.exp lam⌋₊, Real.log (p : ℝ) / p) ≤ 4 * lam := by
  have hexp : 1 ≤ Real.exp lam := Real.one_le_exp_iff.mpr (by linarith)
  have hn : 1 ≤ ⌊Real.exp lam⌋₊ := Nat.le_floor (by simpa using hexp)
  have hnpos : (0 : ℝ) < ⌊Real.exp lam⌋₊ := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (⌊Real.exp lam⌋₊ : ℝ) ≤ lam := by
    simpa only [Real.log_exp] using Real.log_le_log hnpos (Nat.floor_le (Real.exp_pos lam).le)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  exact (prime_log_sum_nat_le _ hn).trans (by linarith)

end MellinWork721
