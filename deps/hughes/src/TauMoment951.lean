import ReduceDraft951

noncomputable section
open Finset Real
namespace ReduceProbe951

theorem tau_succ (k n : ℕ) : TypeI.tau (k + 1) n = ∑ d ∈ n.divisors, TypeI.tau k d := by
  unfold TypeI.tau
  rw [pow_succ, ArithmeticFunction.mul_zeta_apply]

theorem tau_one_arg (k : ℕ) : TypeI.tau k 1 = 1 :=
  (ArithmeticFunction.isMultiplicative_zeta.pow (k := k)).1

theorem tau_prime_step (k e p : ℕ) (hp : p.Prime) :
    TypeI.tau (k + 1) (p ^ (e + 1)) =
      TypeI.tau (k + 1) (p ^ e) + TypeI.tau k (p ^ (e + 1)) := by
  rw [tau_succ, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, tau_succ,
    Nat.sum_divisors_prime_pow hp]

theorem tau_two_prime (e p : ℕ) (hp : p.Prime) : TypeI.tau 2 (p ^ e) = e + 1 := by
  induction e with
  | zero => simpa using tau_one_arg 2
  | succ e ih =>
    rw [show 2 = 1 + 1 from rfl, tau_prime_step 1 e p hp, ih]
    have h : TypeI.tau 1 (p ^ (e + 1)) = 1 := by
      simp [TypeI.tau, ArithmeticFunction.zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
    rw [h]

theorem tau_three_prime_lower (e p : ℕ) (hp : p.Prime) : 2 * e + 1 ≤ TypeI.tau 3 (p ^ e) := by
  induction e with
  | zero => simpa using (tau_one_arg 3).ge
  | succ e ih =>
    rw [show 3 = 2 + 1 from rfl, tau_prime_step 2 e p hp, tau_two_prime (e + 1) p hp]
    norm_num only [Nat.reduceAdd] at *
    omega

theorem tau_four_prime_lower (e p : ℕ) (hp : p.Prime) : (e + 1) ^ 2 ≤ TypeI.tau 4 (p ^ e) := by
  induction e with
  | zero => simpa using (tau_one_arg 4).ge
  | succ e ih =>
    rw [show 4 = 3 + 1 from rfl, tau_prime_step 3 e p hp]
    have := tau_three_prime_lower (e + 1) p hp
    nlinarith

theorem tau_sq_le_tau_four (n : ℕ) : n.divisors.card ^ 2 ≤ TypeI.tau 4 n := by
  by_cases hn : n = 0
  · simp [hn, TypeI.tau]
  rw [Nat.card_divisors hn]
  unfold TypeI.tau
  rw [(ArithmeticFunction.isMultiplicative_zeta.pow (k := 4)).multiplicative_factorization
    (ArithmeticFunction.zeta ^ 4) hn, Nat.prod_factorization_eq_prod_primeFactors, ← Finset.prod_pow]
  exact Finset.prod_le_prod (fun p hp => tau_four_prime_lower _ p (Nat.prime_of_mem_primeFactors hp))

theorem log_nat_nonneg (M : ℕ) : 0 ≤ log (M : ℝ) := by
  by_cases hm : M = 0
  · simp [hm]
  exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)

/-- An elementary divisor-sum bound; no Shiu or arithmetic progression estimate is used. -/
theorem tau_summatory (k M : ℕ) :
    (∑ n ∈ Ioc 0 M, (TypeI.tau (k + 1) n : ℝ)) ≤
      (M : ℝ) * (1 + log M) ^ k := by
  induction k generalizing M with
  | zero =>
    have h : ∀ n ∈ Ioc 0 M, TypeI.tau 1 n = 1 := by
      intro n hn
      simp [TypeI.tau, ArithmeticFunction.zeta_apply_ne (x := n) (Nat.ne_of_gt (mem_Ioc.mp hn).1)]
    simp only [Nat.zero_add, pow_zero, mul_one]
    have hs : (∑ n ∈ Ioc 0 M, (TypeI.tau 1 n : ℝ)) = M := by
      calc
        _ = ∑ n ∈ Ioc 0 M, (1 : ℝ) := by
          apply sum_congr rfl
          intro n hn
          rw [h n hn]
          norm_num
        _ = M := by simp
    exact hs.le
  | succ k ih =>
    by_cases hm : M = 0
    · simp [hm]
    have hM : 0 < M := Nat.pos_of_ne_zero hm
    have hH : 0 ≤ 1 + log (M : ℝ) := by have := log_nat_nonneg M; linarith
    have hconv : (∑ n ∈ Ioc 0 M, TypeI.tau (k + 1 + 1) n) =
        ∑ d ∈ Ioc 0 M, ∑ n ∈ Ioc 0 (M / d), TypeI.tau (k + 1) n := by
      have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum ArithmeticFunction.zeta
        (ArithmeticFunction.zeta ^ (k + 1)) M
      have ht : ArithmeticFunction.zeta * ArithmeticFunction.zeta ^ (k + 1) =
          ArithmeticFunction.zeta ^ (k + 1 + 1) := (pow_succ' _ _).symm
      rw [ht] at h
      calc
        _ = ∑ d ∈ Ioc 0 M, ArithmeticFunction.zeta d *
            ∑ n ∈ Ioc 0 (M / d), TypeI.tau (k + 1) n := h
        _ = _ := by
          apply sum_congr rfl
          intro d hd
          rw [ArithmeticFunction.zeta_apply_ne (by have := (mem_Ioc.mp hd).1; omega), one_mul]
    have hharm : (∑ d ∈ Ioc 0 M, 1 / (d : ℝ)) ≤ 1 + log M := by
      have hset : Ioc 0 M = Icc 1 M := by ext n; simp; omega
      rw [hset]
      have h := harmonic_le_one_add_log M
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
      simpa using h
    calc
      _ = ∑ d ∈ Ioc 0 M, ∑ n ∈ Ioc 0 (M / d), (TypeI.tau (k + 1) n : ℝ) := by exact_mod_cast hconv
      _ ≤ ∑ d ∈ Ioc 0 M, (M : ℝ) / (d : ℝ) * (1 + log M) ^ k := by
        apply sum_le_sum
        intro d hd
        by_cases hz : M / d = 0
        · simp only [hz, Ioc_self, sum_empty]
          positivity
        have hmd : M / d ≤ M := Nat.div_le_self _ _
        have hlog : log (M / d : ℕ) ≤ log (M : ℝ) :=
          log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hmd)
        have hpow : (1 + log (M / d : ℕ)) ^ k ≤ (1 + log (M : ℝ)) ^ k :=
          pow_le_pow_left₀ (by have := log_nat_nonneg (M / d); linarith) (by linarith) k
        exact (ih (M / d)).trans (mul_le_mul Nat.cast_div_le hpow (by positivity) (by positivity))
      _ = (M : ℝ) * (1 + log M) ^ k * ∑ d ∈ Ioc 0 M, 1 / (d : ℝ) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ (M : ℝ) * (1 + log M) ^ k * (1 + log M) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = (M : ℝ) * (1 + log M) ^ (k + 1) := by ring

theorem tau_second_moment : TauSecondMoment := by
  intro M hM
  have hset : Icc 1 M = Ioc 0 M := by ext n; simp; omega
  rw [hset]
  calc
    _ ≤ ∑ n ∈ Ioc 0 M, (TypeI.tau 4 n : ℝ) := by
      apply sum_le_sum
      intro n _
      exact_mod_cast tau_sq_le_tau_four n
    _ ≤ _ := tau_summatory 3 M

end ReduceProbe951
