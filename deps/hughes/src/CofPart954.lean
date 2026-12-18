import CofPins

namespace CofPart954
open Finset

/-- `sPart Z n` divides `n`, and for `n ≠ 0` the rough part is the complementary product. -/
lemma sPart_mul_rough (Z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ArcsAL.sPart Z n *
      (∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z), p ^ n.factorization p) = n := by
  unfold ArcsAL.sPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma sPart_pos (Z : ℝ) (n : ℕ) : 0 < ArcsAL.sPart Z n := by
  unfold ArcsAL.sPart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _

lemma rPart_eq (Z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ArcsAL.rPart Z n =
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z), p ^ n.factorization p := by
  unfold ArcsAL.rPart
  exact Nat.div_eq_of_eq_mul_right (sPart_pos Z n) (sPart_mul_rough Z hn).symm

lemma sPart_zero (Z : ℝ) : ArcsAL.sPart Z 0 = 1 := by
  simp [ArcsAL.sPart]

lemma rPart_zero (Z : ℝ) : ArcsAL.rPart Z 0 = 0 := by
  simp [ArcsAL.rPart]

theorem srPart : CofPins.SRPart := by
  intro Z n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sPart_zero, rPart_zero]
  have hn0 : n ≠ 0 := hn.ne'
  refine ⟨?_, ?_⟩
  · rw [rPart_eq Z hn0]; exact sPart_mul_rough Z hn0
  · rw [rPart_eq Z hn0]
    unfold ArcsAL.sPart
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hp' := Finset.mem_filter.1 hp
    have hq' := Finset.mem_filter.1 hq
    have hpq : p ≠ q := by
      rintro rfl
      exact hq'.2 hp'.2
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp'.1)
      (Nat.prime_of_mem_primeFactors hq'.1) hpq


end CofPart954
