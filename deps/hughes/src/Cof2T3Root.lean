import Cof2T3

/-! Local proof: `Cof2Plan.T3Engine` from the four statements of `Cof2T3`
`T3Split`, `T3Rect`, `T3Count`, `T3Strip` (in this order). `T3Strip` is to be proved from `T3Tau`. -/

namespace Cof2T3Root

open Dirty EngineEnd Finset Cof2Plan Cof2T3

theorem t3engine (hS : T3Split) (hR : T3Rect) (hC : T3Count) (hT : T3Strip) : Cof2Plan.T3Engine := by
  intro hE c κ θ A fa hc hκ hθ hθκ hA hfa
  obtain ⟨Bsep, hBsep0, hStrip⟩ := hT A hA
  have hD : 0 < A + Bsep + 1 := by linarith
  obtain ⟨K0, hK0, Cflat0, hRect⟩ := hR hE c κ θ (A + Bsep + 1) fa hc hκ hθ hθκ hD hfa
  refine ⟨K0, hK0, max Cflat0 1, fun Cflat hCflat ν hν => ?_⟩
  have hC0 : Cflat0 ≤ Cflat := le_trans (le_max_left _ _) hCflat
  have hC1 : 0 < Cflat := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hCflat)
  obtain ⟨Ch, x1, hR1⟩ := hRect Cflat hC0 ν hν
  obtain ⟨c1, x2, hc1, hC2⟩ := hC κ Bsep fa ν hκ hBsep0 hfa hν
  obtain ⟨Cs, x3, hS3⟩ := hStrip c κ θ Bsep fa K0 hc hκ hθ hθκ hfa hK0 le_rfl Cflat hC1 ν hν
  refine ⟨c1 * |Ch| + Cs, max (max x1 x2) (max x3 3), fun x hx X hXK ξ γ hB hξ hγ => ?_⟩
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hxnn : 0 ≤ x := by linarith
  set B0 : ℝ := |Ch| * x * Real.log x ^ (-(A + Bsep + 1)) with hB0
  have hB0nn : 0 ≤ B0 := by
    have : 0 ≤ Real.log x ^ (-(A + Bsep + 1)) := Real.rpow_nonneg hL.le _
    positivity
  have hrect : ∀ D1 D2 : ℝ, RectOK x D1 D2 → ‖RectSum X ξ γ fa ν x κ D1 D2‖ ≤ B0 := by
    intro D1 D2 h
    have h1 := hR1 x hx1 X hXK ξ γ hB hξ hγ D1 D2 h
    have hp : 0 ≤ x * Real.log x ^ (-(A + Bsep + 1)) := mul_nonneg hxnn (Real.rpow_nonneg hL.le _)
    have h2 : Ch * x * Real.log x ^ (-(A + Bsep + 1)) ≤ B0 := by
      rw [hB0, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self Ch) hp
    exact le_trans h1 h2
  have hcells := hC2 x hx2 X ξ γ B0 hB0nn hrect
  have hstrip := hS3 x hx3 X hXK ξ γ hB hξ hγ
  have key : c1 * Real.log x ^ (Bsep + 1) * B0 = c1 * |Ch| * x * Real.log x ^ (-A) := by
    have hpow : Real.log x ^ (Bsep + 1) * Real.log x ^ (-(A + Bsep + 1)) = Real.log x ^ (-A) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
    calc c1 * Real.log x ^ (Bsep + 1) * B0
        = c1 * |Ch| * x * (Real.log x ^ (Bsep + 1) * Real.log x ^ (-(A + Bsep + 1))) := by
          rw [hB0]; ring
      _ = c1 * |Ch| * x * Real.log x ^ (-A) := by rw [hpow]
  rw [hS X ξ γ fa ν x κ (Jof x Bsep)]
  calc ‖Cells X ξ γ fa ν x κ (Jof x Bsep) + Strip X ξ γ fa ν x κ (Jof x Bsep)‖
      ≤ ‖Cells X ξ γ fa ν x κ (Jof x Bsep)‖ + ‖Strip X ξ γ fa ν x κ (Jof x Bsep)‖ := norm_add_le _ _
    _ ≤ c1 * |Ch| * x * Real.log x ^ (-A) + Cs * x * Real.log x ^ (-A) := by
        rw [← key]; exact add_le_add hcells hstrip
    _ = (c1 * |Ch| + Cs) * x * Real.log x ^ (-A) := by ring

end Cof2T3Root
