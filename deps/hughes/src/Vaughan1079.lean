import Cof2Plan

namespace Vaughan1079
open Cof2Plan Finset
set_option maxHeartbeats 800000

lemma rz_mul (Z : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ArcsMS.RZ Z (a*b) = ArcsMS.RZ Z a * ArcsMS.RZ Z b := by
  classical
  have h : (∀ p ∈ (a*b).primeFactors, Z < (p:ℝ)) ↔
      (∀ p ∈ a.primeFactors, Z < (p:ℝ)) ∧ (∀ p ∈ b.primeFactors, Z < (p:ℝ)) := by
    rw [Nat.primeFactors_mul ha hb]
    simp only [Finset.mem_union]
    aesop
  simp only [ArcsMS.RZ, h]
  split_ifs <;> simp_all

lemma rz_div (Z : ℝ) {n d : ℕ} (hd : d ∈ n.divisors) :
    ArcsMS.RZ Z d * ArcsMS.RZ Z (n/d) = ArcsMS.RZ Z n := by
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  have hn0 := (Nat.mem_divisors.mp hd).2
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hnd0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
    (Nat.pos_of_ne_zero hd0)).ne'
  rw [← rz_mul Z hd0 hnd0, Nat.mul_div_cancel' hdvd]

lemma tail_inversion (U : ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors, mu d * cU U (n/d)) =
      if U < (n : ℝ) then ArithmeticFunction.vonMangoldt n else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun l => if U < (l : ℝ) then ArithmeticFunction.vonMangoldt l else 0)
    (g := cU U)).mp (fun _ _ => rfl) n (Nat.pos_of_ne_zero hn)
  rw [Nat.sum_divisorsAntidiagonal (fun d r => (ArithmeticFunction.moebius d : ℝ) * cU U r)] at h
  exact h

lemma log_split (U : ℝ) (r : ℕ) :
    Real.log (r : ℝ) =
      (∑ l ∈ r.divisors, if (l : ℝ) ≤ U then ArithmeticFunction.vonMangoldt l else 0) + cU U r := by
  rw [← ArithmeticFunction.vonMangoldt_sum]
  unfold cU
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases h : (l : ℝ) ≤ U
  · simp [h, not_lt.mpr h]
  · simp only [h, lt_of_not_ge h, ite_false, ite_true, zero_add]

lemma t1_factor (x κ : ℝ) (n : ℕ) :
    t1 x κ n = ArcsMS.RZ (Rough.Zc x κ) n *
      ∑ d ∈ n.divisors, if (d:ℝ) ≤ x^(1/5:ℝ) then
        mu d * Real.log ((n/d:ℕ):ℝ) else 0 := by
  unfold t1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : (d:ℝ) ≤ x^(1/5:ℝ)
  · simp only [h, ite_true]
    have hr := rz_div (Rough.Zc x κ) hd
    calc
      _ = mu d * (ArcsMS.RZ (Rough.Zc x κ) d *
        ArcsMS.RZ (Rough.Zc x κ) (n/d)) * Real.log ((n/d:ℕ):ℝ) := by ring
      _ = _ := by rw [hr]; ring
  · simp only [h, ite_false, mul_zero]

lemma t2_factor (x κ : ℝ) (n : ℕ) :
    t2 x κ n = ArcsMS.RZ (Rough.Zc x κ) n *
      ∑ d ∈ n.divisors, if (d:ℝ) ≤ x^(1/5:ℝ) then
        mu d * ∑ l ∈ (n/d).divisors,
          if (l:ℝ) ≤ x^(1/5:ℝ) then ArithmeticFunction.vonMangoldt l else 0
      else 0 := by
  unfold t2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : (d:ℝ) ≤ x^(1/5:ℝ)
  · simp only [h, true_and, ite_true]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases h' : (l:ℝ) ≤ x^(1/5:ℝ)
    · simp only [h', ite_true]
      have hr := rz_div (Rough.Zc x κ) hd
      have hr' := rz_div (Rough.Zc x κ) hl
      calc
        _ = mu d * ArithmeticFunction.vonMangoldt l *
          (ArcsMS.RZ (Rough.Zc x κ) d *
            (ArcsMS.RZ (Rough.Zc x κ) l * ArcsMS.RZ (Rough.Zc x κ) (n/d/l))) := by ring
        _ = _ := by rw [hr', hr]; ring
    · simp only [h', ite_false, mul_zero]
  · simp only [h, ite_false, mul_zero, false_and, Finset.sum_const_zero]

lemma t3_factor (x κ : ℝ) (n : ℕ) :
    t3 x κ n = ArcsMS.RZ (Rough.Zc x κ) n *
      ∑ d ∈ n.divisors, if x^(1/5:ℝ) < (d:ℝ) then
        mu d * cU (x^(1/5:ℝ)) (n/d) else 0 := by
  unfold t3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : x^(1/5:ℝ) < (d:ℝ)
  · simp only [h, ite_true]
    have hr := rz_div (Rough.Zc x κ) hd
    calc
      _ = mu d * (ArcsMS.RZ (Rough.Zc x κ) d *
        ArcsMS.RZ (Rough.Zc x κ) (n/d)) * cU (x^(1/5:ℝ)) (n/d) := by ring
      _ = _ := by rw [hr]; ring
  · simp only [h, ite_false, mul_zero]

lemma three_terms (x κ : ℝ) (n : ℕ) :
    t1 x κ n - t2 x κ n + t3 x κ n =
      ArcsMS.RZ (Rough.Zc x κ) n * ∑ d ∈ n.divisors, mu d * cU (x^(1/5:ℝ)) (n/d) := by
  rw [t1_factor, t2_factor, t3_factor, ← mul_sub, ← mul_add]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : (d:ℝ) ≤ x^(1/5:ℝ)
  · simp only [h, not_lt.mpr h, ite_true, ite_false, add_zero]
    rw [log_split (x^(1/5:ℝ)) (n/d)]
    ring
  · simp only [h, lt_of_not_ge h, ite_false, ite_true, sub_self, zero_add]

/-- The exact correction outside the interval also covers n = 0 and all real x, κ. -/
lemma residual (x κ : ℝ) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n - (pp x κ n + t1 x κ n - t2 x κ n + t3 x κ n) =
      ArcsMS.RZ (Rough.Zc x κ) n *
        (if (n:ℝ) ≤ x^(1/5:ℝ) then ArithmeticFunction.vonMangoldt n else 0) := by
  have h := three_terms x κ n
  rw [tail_inversion] at h
  unfold pp
  by_cases hU : (n:ℝ) ≤ x^(1/5:ℝ)
  · rw [ite_eq_right (not_lt.mpr hU)] at h
    rw [ite_eq_left hU]
    linarith
  · rw [ite_eq_left (lt_of_not_ge hU)] at h
    rw [ite_eq_right hU]
    linarith

lemma coefficient (x κ : ℝ) {n : ℕ} (hU : x^(1/5:ℝ) < (n:ℝ)) :
    ArithmeticFunction.vonMangoldt n = pp x κ n + t1 x κ n - t2 x κ n + t3 x κ n := by
  have h := three_terms x κ n
  rw [tail_inversion _ n, ite_eq_left hU] at h
  unfold pp
  linarith

lemma main : Cof2Plan.Vaughan := by
  intro x κ F hx
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hU : x^(1/5:ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/5:ℝ) ≤ 1)
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hxn : x < (n:ℝ) := (Nat.floor_lt hx0).mp (Finset.mem_Ioc.mp hn).1
  rw [coefficient x κ (lt_of_le_of_lt hU hxn)]
  push_cast
  ring

end Vaughan1079
