import Trunc1085H

/-!
# unit, part I: the threshold in `x`.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

theorem tendsto_main (κ m : ℝ) (hκ : 0 < κ) :
    Filter.Tendsto (fun L : ℝ => L ^ m * Real.exp (-(L ^ κ) / 100)) Filter.atTop (nhds 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m / κ) (1 / 100) (by norm_num)).comp
    (tendsto_rpow_atTop hκ)
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with L hL
  simp only [Function.comp]
  rw [← Real.rpow_mul hL.le]
  congr 2
  · field_simp
  · ring

theorem eventually_L (κ A : ℝ) (K0 : ℕ) (hκ : 0 < κ) :
    ∀ᶠ L in Filter.atTop, 1 ≤ L ∧
      (2 * L) ^ 6 * (3 * L) ^ K0 * (2 * (3 * L)) * (Real.exp (-(L ^ κ) / 100) * (2 * L) ^ 8) ≤
        L ^ (-A) := by
  set c : ℝ := 2 ^ 6 * 3 ^ K0 * 6 * 2 ^ 8 with hcdef
  have hc : 0 < c := by positivity
  have ht := tendsto_main κ (((15 + K0 : ℕ) : ℝ) + A) hκ
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / c by positivity))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with L hL hL1
  refine ⟨hL1, ?_⟩
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (15 + K0) = L ^ (((15 + K0 : ℕ) : ℝ) + A) * L ^ (-A) := by
    rw [← Real.rpow_add hL0, add_neg_cancel_right, Real.rpow_natCast]
  have heq : (2 * L) ^ 6 * (3 * L) ^ K0 * (2 * (3 * L)) *
      (Real.exp (-(L ^ κ) / 100) * (2 * L) ^ 8) =
      c * (L ^ (15 + K0) * Real.exp (-(L ^ κ) / 100)) := by
    rw [hcdef]; ring
  rw [heq, hsplit]
  have hA : 0 < L ^ (-A) := Real.rpow_pos_of_pos hL0 _
  have h2 : c * (L ^ (((15 + K0 : ℕ) : ℝ) + A) * Real.exp (-(L ^ κ) / 100)) < 1 := by
    rw [lt_div_iff₀ hc] at hL
    rw [mul_comm]; exact hL
  calc c * (L ^ (((15 + K0 : ℕ) : ℝ) + A) * L ^ (-A) * Real.exp (-(L ^ κ) / 100))
      = (c * (L ^ (((15 + K0 : ℕ) : ℝ) + A) * Real.exp (-(L ^ κ) / 100))) * L ^ (-A) := by ring
    _ ≤ 1 * L ^ (-A) := mul_le_mul_of_nonneg_right h2.le hA.le
    _ = L ^ (-A) := one_mul _

/-- Everything the final estimate needs of `x`. -/
def Good (κ A : ℝ) (K0 fa : ℕ) (ν : ℤ) (x : ℝ) : Prop :=
  1 ≤ x ∧ (ν.natAbs : ℝ) + 1 ≤ x ∧ 2 * (fa : ℝ) + 1 ≤ x ∧
    ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ ∧ 2 ≤ Rough.Zc x κ ∧
    ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ Real.log x ∧ 2 ≤ Real.log x ∧
    (2 * Real.log x) ^ 6 * (3 * Real.log x) ^ K0 * (2 * (3 * Real.log x)) *
      (Real.exp (-(Real.log x ^ κ) / 100) * (2 * Real.log x) ^ 8) ≤ Real.log x ^ (-A)

theorem good_eventually (κ A : ℝ) (K0 fa : ℕ) (ν : ℤ) (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∀ᶠ x in Filter.atTop, Good κ A K0 fa ν x := by
  have hZ : Filter.Tendsto (fun x : ℝ => Rough.Zc x κ) Filter.atTop Filter.atTop := by
    unfold Rough.Zc
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by linarith)).comp Real.tendsto_log_atTop)
  have hL := Real.tendsto_log_atTop
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    Filter.eventually_ge_atTop ((ν.natAbs : ℝ) + 1),
    Filter.eventually_ge_atTop (2 * (fa : ℝ) + 1),
    hZ.eventually (Filter.eventually_ge_atTop ((Cof2Plan.M0 fa ν : ℕ) : ℝ)),
    hZ.eventually (Filter.eventually_ge_atTop 2),
    hL.eventually (Filter.eventually_ge_atTop ((Cof2Plan.M0 fa ν : ℕ) : ℝ)),
    hL.eventually (Filter.eventually_ge_atTop 2),
    hL.eventually (eventually_L κ A K0 hκ)] with x h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8.2⟩

end Trunc1085
