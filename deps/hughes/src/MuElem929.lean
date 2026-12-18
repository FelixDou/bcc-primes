import RoughPlan
open Finset
namespace MuElem929
open ArithmeticFunction

lemma ioc_eq (K : ℕ) : Ioc 0 K = Icc 1 K := by ext n; simp; omega

lemma divisor_floor (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Icc 1 K, ((moebius n : ℤ) : ℝ) * (K / n : ℕ) = 1 := by
  have h := sum_Ioc_mul_zeta_eq_sum (moebius : ArithmeticFunction ℝ) K
  rw [coe_moebius_mul_coe_zeta, ioc_eq] at h
  simpa [one_apply, hK] using h.symm

lemma mu_abs (n : ℕ) : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := n))

lemma residue (K n : ℕ) (hn : 0 < n) :
    (K : ℝ) / n - (K / n : ℕ) = (K % n : ℕ) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have he : ((K % n : ℕ) : ℝ) + (n : ℝ) * (K / n : ℕ) = K := by
    exact_mod_cast Nat.mod_add_div K n
  apply (eq_div_iff hn0).2
  field_simp
  nlinarith

lemma main : RoughPlan.MuElem := by
  intro t
  set K := ⌊t⌋₊
  by_cases hK : K = 0
  · simp [hK]
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have he : (K : ℝ) * (∑ n ∈ Icc 1 K, ((moebius n : ℤ) : ℝ) / (n : ℝ)) =
      1 + ∑ n ∈ Icc 2 K, ((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ)) := by
    have hf := divisor_floor K hK1
    have hs : (∑ n ∈ Icc 1 K, ((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ))) =
        ∑ n ∈ Icc 2 K, ((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ)) := by
      rw [← sum_erase_add _ _ (left_mem_Icc.mpr hK1)]
      have hi : Ioc 1 K = Icc 2 K := by ext n; simp; omega
      simp [Icc_erase_left, hi]
      omega
    rw [← hs, ← hf, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro n hn
    have hr := residue K n (mem_Icc.mp hn).1
    rw [← hr]
    ring
  have hb : |∑ n ∈ Icc 2 K, ((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ))| ≤ (K : ℝ) - 1 := by
    calc
      _ ≤ ∑ n ∈ Icc 2 K, |((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc 2 K, (1 : ℝ) := by
        apply sum_le_sum
        intro n hn
        have hnpos : 0 < n := by have := (mem_Icc.mp hn).1; omega
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K % n : ℕ) / (n : ℝ))]
        exact mul_le_one₀ (mu_abs n) (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast (Nat.mod_lt K hnpos).le))
      _ = (K : ℝ) - 1 := by
        simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
  have ha := abs_add_le (1 : ℝ) (∑ n ∈ Icc 2 K, ((moebius n : ℤ) : ℝ) * ((K % n : ℕ) / (n : ℝ)))
  rw [← he, abs_mul, abs_of_pos hKpos, abs_one] at ha
  apply (mul_le_mul_iff_right₀ hKpos).mp
  nlinarith
end MuElem929
