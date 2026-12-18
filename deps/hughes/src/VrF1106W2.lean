import VrF1106Aux

/-!
# VrF1106W2: proof of `Cof2Vr.VrW2Pt` (n131) from `Cof2VrB.VrFactor` (n136), `Cof2VrB.SmoothL1`,
`Cof2VrB.W2Defect`

Cofactor2, Fresh namespace `VrF1106`.
`V_r(W2) = J_N · S_{Z,E}` (VrFactor), `|J_N| ≤ C3 L² |Dsum| + C3 L²/Z²` (W2Defect),
`|Dsum| ≤ |C1| L^{-(A+2B1+4)}` (RoughABody at `cA = 2𝔞+1`), `L^{A+2B1+4} ≤ Z ≤ Z²` eventually, so
`|J_N| ≤ C3 (|C1|+1) L^{-(A+2B1+2)}`; `‖S_{Z,E}‖ ≤ C2 L` (SmoothL1); `K = C2 C3 (|C1|+1)`.
-/

namespace VrF1106

open Finset Cof2Plan

theorem vrW2Pt (hF : Cof2VrB.VrFactor) (hS : Cof2VrB.SmoothL1) (hW : Cof2VrB.W2Defect) :
    Cof2Vr.VrW2Pt := by
  intro hR κ A fa B1 hκ0 hκ1 hA _hfa hB1 ν _hν
  have hcA : (0:ℝ) < 2 * (fa : ℝ) + 1 := by positivity
  obtain ⟨C1, x1, hC1⟩ := hR κ (2 * (fa : ℝ) + 1) (A + 2 * B1 + 4) hκ0 hκ1 hcA (by linarith)
  obtain ⟨xF, hxF⟩ := hF
  obtain ⟨C2, x2, hC2nn, hC2⟩ := hS
  obtain ⟨C3, x4, hC3nn, hC3⟩ := hW κ hκ0 hκ1
  obtain ⟨x3, hx3⟩ := logpow_le_Z B1 κ hκ1
  obtain ⟨x5, hx5⟩ := logpow_le_Z (A + 2 * B1 + 4) κ hκ1
  refine ⟨C2 * C3 * (|C1| + 1), max (max (max x1 xF) (max x2 x4)) (max (max x3 x5) (Real.exp 1)),
    mul_nonneg (mul_nonneg hC2nn hC3nn) (by positivity), ?_⟩
  intro x hx r hr1 hrL N hN1 hNx
  have hA1 : max (max x1 xF) (max x2 x4) ≤ x := le_trans (le_max_left _ _) hx
  have hA2 : max (max x3 x5) (Real.exp 1) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA1
  have hxF' : xF ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA1
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA1
  have hx4 : x4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA1
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA2
  have hx5' : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA2
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hA2
  have hL1 : 1 ≤ Real.log x := one_le_log hxe
  have hL0 : 0 < Real.log x := by linarith
  have hrZ : (r : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) := hrL.trans (hx3 x hx3')
  have hfac := (hxF x hxF' κ fa ν r N hr1 hrZ hN1).2.2
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hJ := hC3 x hx4 N hN1
  have hp4 : 0 ≤ Real.log x ^ (-(A + 2 * B1 + 4)) := Real.rpow_nonneg hL0.le _
  have hp2 : 0 ≤ Real.log x ^ (-(A + 2 * B1 + 2)) := Real.rpow_nonneg hL0.le _
  have hD : |Rough.Dsum x κ N| ≤ |C1| * Real.log x ^ (-(A + 2 * B1 + 4)) := by
    have := (hC1 x hx1 N hN1 hNx).1
    calc |Rough.Dsum x κ N| ≤ C1 * Real.log x ^ (-(A + 2 * B1 + 4)) := this
      _ ≤ |C1| * Real.log x ^ (-(A + 2 * B1 + 4)) := mul_le_mul_of_nonneg_right (le_abs_self _) hp4
  have hZ1 : 1 ≤ Real.exp (Real.log x ^ (1 - κ)) := Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hLp : 0 < Real.log x ^ (A + 2 * B1 + 4) := Real.rpow_pos_of_pos hL0 _
  have hZ2 : Real.log x ^ (A + 2 * B1 + 4) ≤ Real.exp (Real.log x ^ (1 - κ)) ^ 2 := by
    have hZ := hx5 x hx5'
    nlinarith
  have hq : Real.log x ^ (2:ℝ) / Real.exp (Real.log x ^ (1 - κ)) ^ 2 ≤
      Real.log x ^ (-(A + 2 * B1 + 2)) := by
    calc Real.log x ^ (2:ℝ) / Real.exp (Real.log x ^ (1 - κ)) ^ 2
        ≤ Real.log x ^ (2:ℝ) / Real.log x ^ (A + 2 * B1 + 4) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) hLp hZ2
      _ = Real.log x ^ (-(A + 2 * B1 + 2)) := by
          rw [← Real.rpow_sub hL0]
          congr 1
          ring
  have e1 : Real.log x ^ (2:ℝ) * Real.log x ^ (-(A + 2 * B1 + 4)) = Real.log x ^ (-(A + 2 * B1 + 2)) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have t1 : C3 * Real.log x ^ (2:ℝ) * |Rough.Dsum x κ N| ≤
      C3 * |C1| * Real.log x ^ (-(A + 2 * B1 + 2)) := by
    calc C3 * Real.log x ^ (2:ℝ) * |Rough.Dsum x κ N|
        ≤ C3 * Real.log x ^ (2:ℝ) * (|C1| * Real.log x ^ (-(A + 2 * B1 + 4))) :=
          mul_le_mul_of_nonneg_left hD (mul_nonneg hC3nn (Real.rpow_nonneg hL0.le _))
      _ = C3 * |C1| * (Real.log x ^ (2:ℝ) * Real.log x ^ (-(A + 2 * B1 + 4))) := by ring
      _ = C3 * |C1| * Real.log x ^ (-(A + 2 * B1 + 2)) := by rw [e1]
  have t2 : C3 * Real.log x ^ (2:ℝ) / Real.exp (Real.log x ^ (1 - κ)) ^ 2 ≤
      C3 * Real.log x ^ (-(A + 2 * B1 + 2)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq hC3nn
  have hexp : Real.log x ^ (-A - 2 * B1 - 1) = Real.log x ^ (-(A + 2 * B1 + 2)) * Real.log x := by
    rw [← Real.rpow_add_one hL0.ne']
    congr 1
    ring
  have hSb := hC2 x hx2 fa ν (Rough.Zc x κ) r N
  calc _ ≤ (C3 * (|C1| + 1) * Real.log x ^ (-(A + 2 * B1 + 2))) * (C2 * Real.log x) := by
        apply mul_le_mul _ hSb (norm_nonneg _) (by positivity)
        calc _ ≤ _ := hJ
          _ ≤ C3 * |C1| * Real.log x ^ (-(A + 2 * B1 + 2)) + C3 * Real.log x ^ (-(A + 2 * B1 + 2)) :=
              add_le_add t1 t2
          _ = C3 * (|C1| + 1) * Real.log x ^ (-(A + 2 * B1 + 2)) := by ring
    _ = C2 * C3 * (|C1| + 1) * Real.log x ^ (-A - 2 * B1 - 1) := by rw [hexp]; ring

end VrF1106
