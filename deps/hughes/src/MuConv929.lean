import RoughPlan
open Finset Filter
namespace MuConv929
open ArithmeticFunction
lemma ioc_eq (K : ℕ) : Ioc 0 K = Icc 1 K := by ext n; simp; omega

lemma convolution (a : ArithmeticFunction ℝ) (K : ℕ) :
    (∑ n ∈ Icc 1 K, (∑ m ∈ Icc 1 (K / n), a m / (m : ℝ)) / (n : ℝ)) =
      ∑ d ∈ Icc 1 K, (∑ m ∈ d.divisors, a m) / (d : ℝ) := by
  let f : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun n => a n / (n : ℝ), by simp⟩
  have h := sum_Ioc_mul_eq_sum_sum f g K
  simp only [ioc_eq] at h
  have hv (d : ℕ) : (f * g) d = (∑ m ∈ d.divisors, a m) / (d : ℝ) := by
    rw [mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j => f i * g j), sum_div]
    apply sum_congr rfl
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hm).ne'
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_divisors.mp hm).2
    change (↑(d / m) : ℝ)⁻¹ * (a m / m) = a m / d
    rw [Nat.cast_div (Nat.mem_divisors.mp hm).1 hm0]
    field_simp
  simp only [hv] at h
  rw [h]
  apply sum_congr rfl
  intro n hn
  change (∑ m ∈ Icc 1 (K / n), a m / (m : ℝ)) / (n : ℝ) =
    (n : ℝ)⁻¹ * (∑ m ∈ Icc 1 (K / n), a m / (m : ℝ))
  ring

lemma mu_convolution (K : ℕ) (hK : 1 ≤ K) :
    (∑ n ∈ Icc 1 K, (∑ m ∈ Icc 1 (K / n), ((moebius m : ℤ) : ℝ) / (m : ℝ)) / (n : ℝ)) = 1 := by
  have h := convolution (moebius : ArithmeticFunction ℝ) K
  simp only [intCoe_apply] at h
  rw [h]
  have hmu (d : ℕ) : (∑ m ∈ d.divisors, ((moebius m : ℤ) : ℝ)) = if d = 1 then 1 else 0 := by
    have he := congrArg (fun a : ArithmeticFunction ℝ => a d) (coe_moebius_mul_coe_zeta (R := ℝ))
    simpa only [coe_mul_zeta_apply, intCoe_apply, one_apply] using he
  simp_rw [hmu]
  simp [ite_div, hK]

lemma log_convolution (K : ℕ) :
    (∑ n ∈ Icc 1 K, (∑ m ∈ Icc 1 (K / n), ((moebius m : ℤ) : ℝ) * Real.log m / (m : ℝ)) / (n : ℝ)) =
      -(∑ d ∈ Icc 1 K, vonMangoldt d / (d : ℝ)) := by
  let a : ArithmeticFunction ℝ := ⟨fun n => ((moebius n : ℤ) : ℝ) * Real.log n, by simp⟩
  have h := convolution a K
  change (∑ n ∈ Icc 1 K, (∑ m ∈ Icc 1 (K / n), ((moebius m : ℤ) : ℝ) * Real.log m / (m : ℝ)) / (n : ℝ)) =
    ∑ d ∈ Icc 1 K, (∑ m ∈ d.divisors, ((moebius m : ℤ) : ℝ) * Real.log m) / (d : ℝ) at h
  rw [h]
  have hv (d : ℕ) : (∑ m ∈ d.divisors, ((moebius m : ℤ) : ℝ) * Real.log m) = -vonMangoldt d := by
    simpa only [log_apply] using (sum_moebius_mul_log_eq (n := d))
  simp_rw [hv, neg_div, sum_neg_distrib]
end MuConv929
