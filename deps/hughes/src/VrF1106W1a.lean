import VrF1106Aux

/-!
# VrF1106W1a: proof of `Cof2Vr.VrW1aPt` (n129) from `Cof2VrB.VrFactor` (n136) and `Cof2VrB.SmoothL1`

Cofactor2, Fresh namespace `VrF1106`.
`V_r(W1a) = Dsum · S_{Z,E}` (VrFactor, `r ≤ L^{B1} ≤ Z` eventually), `|Dsum| ≤ |C1| L^{-(A+2B1+2)}`
(RoughABody at `cA = 2𝔞+1`), `‖S_{Z,E}‖ ≤ C2 L` (SmoothL1); `K = |C1| C2`.
-/

namespace VrF1106

open Finset Cof2Plan

theorem vrW1aPt (hF : Cof2VrB.VrFactor) (hS : Cof2VrB.SmoothL1) : Cof2Vr.VrW1aPt := by
  intro hR κ A fa B1 hκ0 hκ1 hA _hfa hB1 ν _hν
  have hcA : (0:ℝ) < 2 * (fa : ℝ) + 1 := by positivity
  obtain ⟨C1, x1, hC1⟩ := hR κ (2 * (fa : ℝ) + 1) (A + 2 * B1 + 2) hκ0 hκ1 hcA (by linarith)
  obtain ⟨xF, hxF⟩ := hF
  obtain ⟨C2, x2, hC2nn, hC2⟩ := hS
  obtain ⟨x3, hx3⟩ := logpow_le_Z B1 κ hκ1
  refine ⟨|C1| * C2, max (max x1 xF) (max x2 (max x3 (Real.exp 1))),
    mul_nonneg (abs_nonneg _) hC2nn, ?_⟩
  intro x hx r hr1 hrL N hN1 hNx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxF' : xF ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3' : x3 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hxe : Real.exp 1 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hL1 : 1 ≤ Real.log x := one_le_log hxe
  have hL0 : 0 < Real.log x := by linarith
  have hrZ : (r : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) := hrL.trans (hx3 x hx3')
  have hfac := (hxF x hxF' κ fa ν r N hr1 hrZ hN1).1
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hp : 0 ≤ Real.log x ^ (-(A + 2 * B1 + 2)) := Real.rpow_nonneg hL0.le _
  have hD : |Rough.Dsum x κ N| ≤ |C1| * Real.log x ^ (-(A + 2 * B1 + 2)) := by
    have := (hC1 x hx1 N hN1 hNx).1
    calc |Rough.Dsum x κ N| ≤ C1 * Real.log x ^ (-(A + 2 * B1 + 2)) := this
      _ ≤ |C1| * Real.log x ^ (-(A + 2 * B1 + 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
  have hSb := hC2 x hx2 fa ν (Rough.Zc x κ) r N
  have hexp : Real.log x ^ (-A - 2 * B1 - 1) = Real.log x ^ (-(A + 2 * B1 + 2)) * Real.log x := by
    rw [← Real.rpow_add_one hL0.ne']
    congr 1
    ring
  calc |Rough.Dsum x κ N| *
        ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν (Rough.Zc x κ) y : ℝ) : ℂ)) r N‖
      ≤ (|C1| * Real.log x ^ (-(A + 2 * B1 + 2))) * (C2 * Real.log x) :=
        mul_le_mul hD hSb (norm_nonneg _) (mul_nonneg (abs_nonneg _) hp)
    _ = |C1| * C2 * Real.log x ^ (-A - 2 * B1 - 1) := by rw [hexp]; ring

end VrF1106
