import DivisorCore907

namespace Conductor907
open Classical Finset TypeI
noncomputable section

def massAF (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (tau k n : ℝ) / n, by simp⟩

theorem massAF_nonneg (k n : ℕ) : 0 ≤ massAF k n := by
  change 0 ≤ (tau k n : ℝ) / n
  positivity

theorem massAF_one (n : ℕ) : massAF 1 n = (n : ℝ)⁻¹ := by
  by_cases hn : n = 0
  · simp [hn, massAF]
  · simp [massAF, tau, hn, one_div]

theorem massAF_succ (k : ℕ) : massAF (k + 1) = massAF k * massAF 1 := by
  ext n
  change (tau (k + 1) n : ℝ) / n = _
  rw [tau_succ, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => massAF k a * massAF 1 b)]
  apply sum_congr rfl
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  rw [massAF_one]
  change (tau k d : ℝ) / n = (tau k d : ℝ) / d * (↑(n / d))⁻¹
  rw [← one_div, div_mul_div_comm, mul_one, ← Nat.cast_mul,
    Nat.mul_div_cancel' hdn]

theorem massAF_sum_le (k Q : ℕ) :
    ∑ n ∈ Ioc 0 Q, massAF k n ≤ (∑ n ∈ Ioc 0 Q, (n : ℝ)⁻¹) ^ k := by
  induction k with
  | zero =>
    have h : ∑ n ∈ Ioc 0 Q, massAF 0 n ≤ ∑ n ∈ Ioc 0 Q, if n = 1 then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro n _
      simp only [massAF, tau, pow_zero, ArithmeticFunction.one_apply]
      split_ifs with h
      · subst n; norm_num
      · simp [h]
    exact h.trans (by simp only [sum_ite_eq', mem_Ioc, zero_lt_one, and_true, true_and, pow_zero]; split_ifs <;> norm_num)
  | succ k ih =>
    rw [massAF_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ v ∈ Ioc 0 Q ×ˢ Ioc 0 Q, massAF k v.1 * massAF 1 v.2 := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro v _ _
        exact mul_nonneg (massAF_nonneg _ _) (massAF_nonneg _ _)
      _ = (∑ n ∈ Ioc 0 Q, massAF k n) * (∑ n ∈ Ioc 0 Q, (n : ℝ)⁻¹) := by
        rw [sum_product, sum_mul_sum]
        simp_rw [massAF_one]
      _ ≤ (∑ n ∈ Ioc 0 Q, (n : ℝ)⁻¹) ^ k * (∑ n ∈ Ioc 0 Q, (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right ih (sum_nonneg fun _ _ => by positivity)
      _ = _ := (pow_succ _ _).symm

theorem harmonic_divisor_bound (k Q : ℕ) :
    ∑ j ∈ range Q, (tau k (j + 1) : ℝ) / (j + 1) ≤
      (1 + Real.log (Q : ℝ)) ^ k := by
  have hr : ∑ j ∈ range Q, (tau k (j + 1) : ℝ) / (j + 1) =
      ∑ n ∈ Ioc 0 Q, massAF k n := by
    exact sum_bij (fun j _ => j + 1) (by intro j hj; simp only [mem_Ioc, mem_range] at *; omega)
      (by intro a ha b hb he; omega)
      (by intro n hn; exact ⟨n - 1, by simp only [mem_range, mem_Ioc] at *; omega, by simp only [mem_Ioc] at hn; omega⟩)
      (by intro j _; simp [massAF])
  rw [hr]
  refine (massAF_sum_le k Q).trans ?_
  have hh : ∑ n ∈ Ioc 0 Q, (n : ℝ)⁻¹ = (harmonic Q : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    congr 1
  rw [hh]
  exact pow_le_pow_left₀ (by rw [← hh]; exact sum_nonneg fun _ _ => by positivity) (harmonic_le_one_add_log Q) k

theorem weighted_pointwise (k n : ℕ) (hn : n ≠ 0) :
    (tau k n : ℝ) ^ 3 * n.divisors.card / n.totient ≤
      (tau (2 ^ (3 * k + 2)) n : ℝ) / n := by
  have hp : 0 < (n.totient : ℝ) := Nat.cast_pos.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have ht : tau k n ^ 3 * n.divisors.card ^ 2 ≤ tau (2 ^ (3 * k + 2)) n := by
    calc
      _ ≤ (n.divisors.card ^ k) ^ 3 * n.divisors.card ^ 2 := by
        gcongr
        exact tau_le_divisor_pow k n hn
      _ = n.divisors.card ^ (3 * k + 2) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ _ := divisor_power_le_tau _ _ hn
  have hphi : (n : ℝ) ≤ n.totient * (n.divisors.card : ℝ) := by
    exact_mod_cast le_totient_mul_divisor_card n hn
  have htr : (tau k n : ℝ) ^ 3 * (n.divisors.card : ℝ) ^ 2 ≤
      (tau (2 ^ (3 * k + 2)) n : ℝ) := by exact_mod_cast ht
  apply (div_le_div_iff₀ hp hnR).mpr
  have hmul := mul_le_mul_of_nonneg_left hphi
    (show 0 ≤ (tau k n : ℝ) ^ 3 * (n.divisors.card : ℝ) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right htr hp.le
  nlinarith

theorem weighted_divisor_sum (k Q : ℕ) :
    ∑ j ∈ range Q, (tau k (j + 1) : ℝ) ^ 3 * (j + 1).divisors.card /
      (j + 1).totient ≤ (1 + Real.log (Q : ℝ)) ^ (2 ^ (3 * k + 2)) := by
  have h := (sum_le_sum (s := range Q) fun j _ => weighted_pointwise k (j + 1) (by omega))
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact h.trans (harmonic_divisor_bound _ Q)

end
end Conductor907
