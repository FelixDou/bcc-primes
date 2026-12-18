import MsPlan

namespace MellinWork721
open Finset

theorem smoothHarm : ArcsMSPlan.SmoothHarm := by
  intro Z x D hx hD
  have hxpos : 0 < x := by linarith
  have hxnonneg : 0 ≤ x := hxpos.le
  have hlog1 : 1 ≤ Real.log x := by
    have hxe : Real.exp 1 ≤ x := (Real.exp_one_lt_three.le).trans hx
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hDx : D ≤ x ^ 2 := hD.trans (by nlinarith)
  have hsqrt : Real.sqrt D ≤ x := by
    calc
      Real.sqrt D ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hDx
      _ = x := Real.sqrt_sq hxnonneg
  let n : ℕ := ⌊Real.sqrt D⌋₊
  have hnx : (n : ℝ) ≤ x := (Nat.floor_le (Real.sqrt_nonneg D)).trans hsqrt
  have hsub : ∑ a ∈ (Icc 1 n).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z),
      (1 / (a : ℝ)) ≤ ∑ a ∈ Icc 1 n, (1 / (a : ℝ)) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro a _ _
    positivity
  have heq : (∑ a ∈ Icc 1 n, (1 / (a : ℝ))) = (harmonic n : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  by_cases hn : n = 0
  · simpa [n, hn] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ Real.log x))
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc
      _ ≤ ∑ a ∈ Icc 1 n, (1 / (a : ℝ)) := hsub
      _ = (harmonic n : ℝ) := heq
      _ ≤ 1 + Real.log n := harmonic_le_one_add_log n
      _ ≤ 1 + Real.log x := add_le_add le_rfl (Real.log_le_log hnpos hnx)
      _ ≤ 2 * Real.log x := by linarith

end MellinWork721
