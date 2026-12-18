import Cof2T3
noncomputable section
open Finset Real
namespace CofT3Moments1099
theorem ratio_three_cert (a : Nat) : (a+81)*(a+1)^3 = (a+3)^4 + 8*a*(17 + 24*a + 9*a^2) := by ring
theorem ratio_two_cert (a : Nat) : (a+16)*(a+1)^3 = (a+2)^4 + a*(17 + 27*a + 11*a^2) := by ring
theorem ratio_three (a : Nat) : (a+3)^4 <= (a+81)*(a+1)^3 := by
  rw [ratio_three_cert]; omega
theorem ratio_two (a : Nat) : (a+2)^4 <= (a+16)*(a+1)^3 := by
  rw [ratio_two_cert]; omega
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

theorem fourth_moment (M : ℕ) :
    (∑ n ∈ Ioc 0 M, (n.divisors.card : ℝ) ^ 4) ≤
      (M : ℝ) * (1 + Real.log M) ^ 15 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 M, (TypeI.tau 16 n : ℝ) := by
      apply sum_le_sum
      intro n _
      exact_mod_cast tau_card_fourth n
    _ ≤ _ := tau_summatory 15 M
/-- Generic transport handles every collapsed nonpositive toNat value by F(0)=0. -/
theorem affine_transport (T : Finset ℕ) (fa : ℕ) (ν : ℤ) (H : ℕ)
    (hfa : 1 ≤ fa) (F : ℕ → ℝ) (hF0 : F 0 = 0) (hF : ∀ n, 0 ≤ F n)
    (hH : ∀ n ∈ T, ((fa : ℤ) * n + ν).toNat ≤ H) :
    (∑ n ∈ T, F (((fa : ℤ) * n + ν).toNat)) ≤ ∑ m ∈ Icc 1 H, F m := by
  classical
  let j : ℕ → ℕ := fun n => ((fa : ℤ) * n + ν).toNat
  let U := T.filter (fun n => 0 < j n)
  have hz : ∀ n ∈ T, n ∉ U → F (j n) = 0 := by
    intro n hn hnu
    have hjn : j n = 0 := by
      by_contra hj
      exact hnu (mem_filter.mpr ⟨hn, Nat.pos_of_ne_zero hj⟩)
    rw [hjn, hF0]
  have hinj : Set.InjOn j (U : Set ℕ) := by
    intro n hn m hm heq
    have hnpos : 0 < (fa : ℤ) * n + ν := Int.pos_iff_toNat_pos.mpr (mem_filter.mp hn).2
    have hmpos : 0 < (fa : ℤ) * m + ν := Int.pos_iff_toNat_pos.mpr (mem_filter.mp hm).2
    have heq' := congrArg (fun t : ℕ => (t : ℤ)) heq
    dsimp [j] at heq'
    rw [Int.toNat_of_nonneg hnpos.le, Int.toNat_of_nonneg hmpos.le] at heq'
    have hfa0 : (fa : ℤ) ≠ 0 := by exact_mod_cast (by omega : fa ≠ 0)
    have : (n : ℤ) = m := mul_left_cancel₀ hfa0 (add_right_cancel heq')
    exact_mod_cast this
  have hsub : U.image j ⊆ Icc 1 H := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨(mem_filter.mp hn).2, hH n (mem_filter.mp hn).1⟩
  calc
    _ = ∑ n ∈ U, F (j n) := (sum_subset (filter_subset _ _) hz).symm
    _ = ∑ m ∈ U.image j, F m := (sum_image hinj).symm
    _ ≤ ∑ m ∈ Icc 1 H, F m := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hF n)


end CofT3Moments1099
