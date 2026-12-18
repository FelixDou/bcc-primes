import MellinPrimeLog721
import MellinFactorCompare721
import MellinRegularEuler721

namespace MellinWork721
open Finset

theorem shifted_euler_product_bound (lam : ℝ) (hlam : 1 ≤ lam) :
    (∏ p ∈ Nat.primesLE ⌊Real.exp lam⌋₊,
      (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹) ≤
      (2 * Real.exp (68 / 7 : ℝ)) * lam := by
  classical
  have hlampos : 0 < lam := by linarith
  have hbeta : 0 < 1 / lam := by positivity
  let P := Nat.primesLE ⌊Real.exp lam⌋₊
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hplog : ∀ p ∈ P, Real.log (p : ℝ) ≤ lam := by
    intro p hp
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (hprime p hp).pos
    have hpexp : (p : ℝ) ≤ Real.exp lam :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le (Real.exp_pos lam).le)
    simpa only [Real.log_exp] using Real.log_le_log hpR hpexp
  have hpowneg : -1 + 1 / (16 * lam) < 0 := by
    have h : 1 / (16 * lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hfirst : ∀ p ∈ P, 0 ≤ (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹ := by
    intro p hp
    apply inv_nonneg.mpr
    have h := Real.rpow_lt_one_of_one_lt_of_neg
      (show (1 : ℝ) < p by exact_mod_cast (hprime p hp).one_lt) hpowneg
    linarith
  have hregular : 0 ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹ := by
    apply prod_nonneg
    intro p hp
    apply inv_nonneg.mpr
    have h := Real.rpow_lt_one_of_one_lt_of_neg
      (show (1 : ℝ) < p by exact_mod_cast (hprime p hp).one_lt)
      (show -1 - 1 / lam < 0 by linarith)
    linarith
  have hsum : (17 / (7 * lam)) * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ 68 / 7 := by
    have h := mul_le_mul_of_nonneg_left (prime_log_sum_exp_le lam hlam)
      (by positivity : 0 ≤ 17 / (7 * lam))
    have heq : (17 / (7 * lam)) * (4 * lam) = (68 / 7 : ℝ) := by field_simp; norm_num
    exact h.trans_eq heq
  have hreg1 : (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) ≤ 1 + lam := by
    simpa only [one_div_one_div] using regular_euler_product_le (Real.exp lam) (1 / lam) hbeta
  have hreg2 : (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) ≤ 2 * lam :=
    hreg1.trans (by linarith)
  calc
    _ ≤ ∏ p ∈ P, ((1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹ *
        Real.exp ((17 / (7 * lam)) * (Real.log (p : ℝ) / p))) := by
      apply prod_le_prod₀ hfirst
      intro p hp
      exact euler_factor_compare lam hlam p (hprime p hp) (hplog p hp)
    _ = (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) *
        Real.exp ((17 / (7 * lam)) * (∑ p ∈ P, Real.log (p : ℝ) / p)) := by
      rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
    _ ≤ (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) * Real.exp (68 / 7 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hregular
    _ ≤ (2 * lam) * Real.exp (68 / 7 : ℝ) :=
      mul_le_mul_of_nonneg_right hreg2 (Real.exp_pos _).le
    _ = _ := by ring

theorem rankin : ArcsMSPlan.Rankin :=
  rankin_of_euler_bound (2 * Real.exp (68 / 7 : ℝ)) shifted_euler_product_bound

end MellinWork721
