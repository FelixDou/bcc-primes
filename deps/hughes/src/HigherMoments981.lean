import TypeIPieces972

/-! Proof of the frozen statement CofTypeI959.HigherMoments (node n116).
 Consolidated from local Moments959 and Certificates959 (n97); the two ratio
 certificates are exact polynomial identities checked by `ring`.
 Fresh namespace; no frozen definition is restated. -/
noncomputable section
open Finset
namespace Gate981Mom

theorem ratio_three_cert (a : ℕ) :
    (a + 81) * (a + 1) ^ 3 = (a + 3) ^ 4 + 8 * a * (17 + 24 * a + 9 * a ^ 2) := by ring
theorem ratio_two_cert (a : ℕ) :
    (a + 16) * (a + 1) ^ 3 = (a + 2) ^ 4 + a * (17 + 27 * a + 11 * a ^ 2) := by ring
theorem ratio_three (a : ℕ) : (a + 3) ^ 4 ≤ (a + 81) * (a + 1) ^ 3 := by
  rw [ratio_three_cert]; exact Nat.le_add_right _ _
theorem ratio_two (a : ℕ) : (a + 2) ^ 4 ≤ (a + 16) * (a + 1) ^ 3 := by
  rw [ratio_two_cert]; exact Nat.le_add_right _ _

theorem tau_prime_choose (k e p : ℕ) (hp : p.Prime) :
    TypeI.tau (k + 1) (p ^ e) = (e + k).choose k := by
  induction k generalizing e with
  | zero => simp [TypeI.tau, ArithmeticFunction.zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    have hs : ∀ n : ℕ, TypeI.tau (k + 1 + 1) n = ∑ d ∈ n.divisors, TypeI.tau (k + 1) d := by
      intro n
      unfold TypeI.tau
      rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
    rw [hs, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    simpa [Nat.add_assoc] using Nat.sum_range_add_choose e k

theorem tau_prime_ratio (k e p : ℕ) (hp : p.Prime) :
    (e + 1) * TypeI.tau (k + 1) (p ^ (e + 1)) =
      (e + k + 1) * TypeI.tau (k + 1) (p ^ e) := by
  rw [tau_prime_choose k (e + 1) p hp, tau_prime_choose k e p hp]
  have h := Nat.choose_mul_succ_eq (e + k) k
  have hs : e + k + 1 - k = e + 1 := by omega
  rw [hs] at h
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm] using h.symm

theorem tau_prime_fourth_of_ratio (k K : ℕ)
    (h : ∀ e : ℕ, (e + k + 1) ^ 4 ≤ (e + K + 1) * (e + 1) ^ 3)
    (p : ℕ) (hp : p.Prime) (e : ℕ) :
    TypeI.tau (k + 1) (p ^ e) ^ 4 ≤ TypeI.tau (K + 1) (p ^ e) := by
  induction e with
  | zero =>
    rw [tau_prime_choose k 0 p hp, tau_prime_choose K 0 p hp]
    simp
  | succ e ih =>
    have hs := tau_prime_ratio k e p hp
    have hL := tau_prime_ratio K e p hp
    have hmul : (e + 1) ^ 4 * TypeI.tau (k + 1) (p ^ (e + 1)) ^ 4 ≤
        (e + 1) ^ 4 * TypeI.tau (K + 1) (p ^ (e + 1)) := by
      calc
        _ = ((e + 1) * TypeI.tau (k + 1) (p ^ (e + 1))) ^ 4 := (mul_pow _ _ _).symm
        _ = ((e + k + 1) * TypeI.tau (k + 1) (p ^ e)) ^ 4 := by rw [hs]
        _ = (e + k + 1) ^ 4 * TypeI.tau (k + 1) (p ^ e) ^ 4 := mul_pow _ _ _
        _ ≤ ((e + K + 1) * (e + 1) ^ 3) * TypeI.tau (K + 1) (p ^ e) :=
          Nat.mul_le_mul (h e) ih
        _ = (e + 1) ^ 3 * ((e + K + 1) * TypeI.tau (K + 1) (p ^ e)) := by ring
        _ = (e + 1) ^ 3 * ((e + 1) * TypeI.tau (K + 1) (p ^ (e + 1))) := by rw [hL]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

theorem tau_factorization (k n : ℕ) (hn : n ≠ 0) :
    TypeI.tau k n = ∏ p ∈ n.primeFactors, TypeI.tau k (p ^ n.factorization p) := by
  unfold TypeI.tau
  rw [(ArithmeticFunction.isMultiplicative_zeta.pow (k := k)).multiplicative_factorization
    (ArithmeticFunction.zeta ^ k) hn, Nat.prod_factorization_eq_prod_primeFactors]

theorem tau_three_fourth (n : ℕ) : TypeI.tau 3 n ^ 4 ≤ TypeI.tau 81 n := by
  by_cases hn : n = 0
  · simp [hn, TypeI.tau]
  rw [tau_factorization 3 n hn, tau_factorization 81 n hn, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  intro p hp
  exact tau_prime_fourth_of_ratio 2 80
    (by intro e; simpa [Nat.add_assoc] using ratio_three e)
    p (Nat.prime_of_mem_primeFactors hp) _

theorem tau_two_eq_card (n : ℕ) : TypeI.tau 2 n = n.divisors.card := by
  by_cases hn : n = 0
  · simp [hn, TypeI.tau]
  rw [tau_factorization 2 n hn, Nat.card_divisors hn]
  apply Finset.prod_congr rfl
  intro p hp
  simpa using tau_prime_choose 1 (n.factorization p) p (Nat.prime_of_mem_primeFactors hp)

theorem tau_card_fourth (n : ℕ) : n.divisors.card ^ 4 ≤ TypeI.tau 16 n := by
  rw [← tau_two_eq_card]
  by_cases hn : n = 0
  · simp [hn, TypeI.tau]
  rw [tau_factorization 2 n hn, tau_factorization 16 n hn, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  intro p hp
  exact tau_prime_fourth_of_ratio 1 15
    (by intro e; simpa [Nat.add_assoc] using ratio_two e)
    p (Nat.prime_of_mem_primeFactors hp) _

theorem higher_moments : CofTypeI959.HigherMoments := by
  refine ⟨tau_three_fourth, tau_card_fourth, ?_⟩
  intro hs M
  constructor
  · calc
      _ ≤ ∑ n ∈ Ioc 0 M, (TypeI.tau 81 n : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        exact_mod_cast tau_three_fourth n
      _ ≤ _ := hs 80 M
  · calc
      _ ≤ ∑ n ∈ Ioc 0 M, (TypeI.tau 16 n : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        exact_mod_cast tau_card_fourth n
      _ ≤ _ := hs 15 M

end Gate981Mom
