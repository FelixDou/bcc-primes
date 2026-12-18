import Trunc1085F

/-!
# unit, part G: the exact coefficient of `T1 - T2` minus its truncation, and its bound.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

section T12G

variable (x κ : ℝ) (fa : ℕ) (ν : ℤ)

theorem sumW1a (n : ℕ) : ∑ y ∈ n.divisors, Cof2Plan.W1a x κ fa ν y =
    ∑ d ∈ n.divisors, αf x κ d * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d) := by
  rw [Finset.sum_congr rfl (fun y _ => W1a_conv x κ fa ν y), sum_divisors_conv]

theorem sumW1 (n : ℕ) : ∑ y ∈ n.divisors, Cof2Plan.W1 x κ fa ν y =
    -∑ d ∈ n.divisors, αLf x κ d * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d) := by
  rw [Finset.sum_congr rfl (fun y _ => W1_conv x κ fa ν y), Finset.sum_neg_distrib,
    sum_divisors_conv]

theorem sumW2 (n : ℕ) : ∑ y ∈ n.divisors, Cof2Plan.W2 x κ fa ν y =
    ∑ d ∈ n.divisors, αf x κ d *
      ∑ l ∈ (n / d).divisors, lamf x κ l * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d / l) := by
  rw [Finset.sum_congr rfl (fun y _ => W2_conv x κ fa ν y), sum_divisors_conv]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_assoc (lamf x κ) (βf x κ fa ν) (ArithmeticFunction.zeta : ArithmeticFunction ℝ), conv_apply]

theorem coef12_eq (n : ℕ) (hn : n ≠ 0) (hc : Nat.Coprime n (Cof2Plan.M0 fa ν)) :
    Cof2Plan.t1 x κ n - Cof2Plan.t2 x κ n -
      (Real.log n * ∑ y ∈ n.divisors, Cof2Plan.W1a x κ fa ν y +
        1 * ∑ y ∈ n.divisors, Cof2Plan.W1 x κ fa ν y - 1 * ∑ y ∈ n.divisors, Cof2Plan.W2 x κ fa ν y) =
    ∑ d ∈ n.divisors, (αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d)) -
      αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)) := by
  rw [t1_conv, t2_conv, sumW1a, sumW1, sumW2]
  have key : ∀ d ∈ n.divisors,
      αf x κ d * (ArcsMS.RZ (Rough.Zc x κ) (n / d) * Real.log ((n / d : ℕ) : ℝ)) -
        αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * ArcsMS.RZ (Rough.Zc x κ) (n / d / l) -
        (Real.log n * (αf x κ d * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d)) -
          αLf x κ d * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d) -
          αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d / l)) =
      αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d)) -
        αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l) := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
    have hck : Nat.Coprime (n / d) (Cof2Plan.M0 fa ν) :=
      Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdn) hc
    have hsplit := RZ_split x κ fa ν (n / d) hck
    have hlog : Real.log ((n / d : ℕ) : ℝ) = Real.log n - Real.log d := by
      rw [Nat.cast_div hdn (by exact_mod_cast hd0),
        Real.log_div (by exact_mod_cast hn) (by exact_mod_cast hd0)]
    have hl : ∑ l ∈ (n / d).divisors, lamf x κ l * ArcsMS.RZ (Rough.Zc x κ) (n / d / l) =
        ∑ l ∈ (n / d).divisors, lamf x κ l * (βf x κ fa ν * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (n / d / l) +
        ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      have hlk := Nat.dvd_of_mem_divisors hl
      rw [RZ_split x κ fa ν (n / d / l)
        (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hlk) hck)]
      ring
    rw [hl, hsplit, αLf_apply, hlog]
    ring
  rw [← Finset.sum_congr rfl key]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_neg_distrib]
  ring

theorem abs_RZ_le (Z : ℝ) (m : ℕ) : |ArcsMS.RZ Z m| ≤ 1 := by
  unfold ArcsMS.RZ; split_ifs <;> norm_num

theorem abs_αf_le (d : ℕ) : |αf x κ d| ≤ 1 := by
  rw [αf_apply]
  split_ifs
  · rw [abs_mul]
    calc |Cof2Plan.mu d| * |ArcsMS.RZ (Rough.Zc x κ) d| ≤ 1 * 1 :=
          mul_le_mul (abs_mu_le d) (abs_RZ_le _ _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp

theorem abs_lamf_le (l : ℕ) : |lamf x κ l| ≤ ArithmeticFunction.vonMangoldt l := by
  rw [lamf_apply]
  split_ifs
  · rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ArithmeticFunction.vonMangoldt l * |ArcsMS.RZ (Rough.Zc x κ) l|
        ≤ ArithmeticFunction.vonMangoldt l * 1 :=
          mul_le_mul_of_nonneg_left (abs_RZ_le _ _) ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt l := mul_one _
  · simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem gS_mono {Z E : ℝ} {k m : ℕ} (hkm : k ∣ m) (hm : m ≠ 0) : gS Z E k ≤ gS Z E m := by
  classical
  unfold gS
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter _ (Nat.divisors_subset_of_dvd hm hkm))

theorem Tz_le (k : ℕ) : |Tz x κ fa ν k| ≤ gS (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) k :=
  tail_le le_rfl k

/-- `|coef_12(n)| ≤ 2 log n ∑_{d ∣ n} g(d)` for `(n, M0) = 1`. -/
theorem coef12_le (n : ℕ) (hn : n ≠ 0) (hc : Nat.Coprime n (Cof2Plan.M0 fa ν)) :
    |Cof2Plan.t1 x κ n - Cof2Plan.t2 x κ n -
      (Real.log n * ∑ y ∈ n.divisors, Cof2Plan.W1a x κ fa ν y +
        1 * ∑ y ∈ n.divisors, Cof2Plan.W1 x κ fa ν y - 1 * ∑ y ∈ n.divisors, Cof2Plan.W2 x κ fa ν y)|
      ≤ 2 * Real.log n * ∑ d ∈ n.divisors, gS (Rough.Zc x κ) (x ^ (1 / 100 : ℝ)) d := by
  rw [coef12_eq x κ fa ν n hn hc]
  set g := gS (Rough.Zc x κ) (x ^ (1 / 100 : ℝ))
  have hb : ∀ d ∈ n.divisors,
      |αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d)) -
        αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)|
      ≤ 2 * Real.log n * g (n / d) := by
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
    have hk0 : n / d ≠ 0 := by
      intro h0; rw [Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero hd0)] at h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) (not_le.2 h0)
    have hlogk0 : 0 ≤ Real.log ((n / d : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hlogk : Real.log ((n / d : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0)
        (by exact_mod_cast Nat.div_le_self n d)
    have hg0 : 0 ≤ g (n / d) := gS_nonneg _ _ _
    have h1 : |αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d))|
        ≤ Real.log n * g (n / d) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hlogk0]
      calc |αf x κ d| * (Real.log ((n / d : ℕ) : ℝ) * |Tz x κ fa ν (n / d)|)
          ≤ 1 * (Real.log n * g (n / d)) :=
            mul_le_mul (abs_αf_le x κ d) (mul_le_mul hlogk (Tz_le x κ fa ν _) (abs_nonneg _)
              (Real.log_natCast_nonneg _)) (by positivity) zero_le_one
        _ = Real.log n * g (n / d) := one_mul _
    have h2 : |αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)|
        ≤ Real.log n * g (n / d) := by
      rw [abs_mul]
      have hs : |∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)|
          ≤ Real.log ((n / d : ℕ) : ℝ) * g (n / d) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l ∈ (n / d).divisors, |lamf x κ l * Tz x κ fa ν (n / d / l)|
            ≤ ∑ l ∈ (n / d).divisors, ArithmeticFunction.vonMangoldt l * g (n / d) := by
              apply Finset.sum_le_sum
              intro l hl
              rw [abs_mul]
              apply mul_le_mul (abs_lamf_le x κ l) _ (abs_nonneg _)
                ArithmeticFunction.vonMangoldt_nonneg
              exact (Tz_le x κ fa ν _).trans
                (gS_mono (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hl)) hk0)
          _ = Real.log ((n / d : ℕ) : ℝ) * g (n / d) := by
              rw [← Finset.sum_mul, ArithmeticFunction.vonMangoldt_sum]
      calc |αf x κ d| * |∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)|
          ≤ 1 * (Real.log n * g (n / d)) :=
            mul_le_mul (abs_αf_le x κ d) (hs.trans (mul_le_mul_of_nonneg_right hlogk hg0))
              (abs_nonneg _) zero_le_one
        _ = Real.log n * g (n / d) := one_mul _
    calc _ ≤ |αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d))| +
          |αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)| := abs_sub _ _
      _ ≤ Real.log n * g (n / d) + Real.log n * g (n / d) := add_le_add h1 h2
      _ = 2 * Real.log n * g (n / d) := by ring
  calc _ ≤ ∑ d ∈ n.divisors, |αf x κ d * (Real.log ((n / d : ℕ) : ℝ) * Tz x κ fa ν (n / d)) -
        αf x κ d * ∑ l ∈ (n / d).divisors, lamf x κ l * Tz x κ fa ν (n / d / l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors, 2 * Real.log n * g (n / d) := Finset.sum_le_sum hb
    _ = 2 * Real.log n * ∑ d ∈ n.divisors, g d := by
        rw [← Finset.mul_sum, Nat.sum_div_divisors n g]

end T12G

end Trunc1085
