import MVptsIntervals666
import MVptsAnalysis666

namespace MVptsProof666
open ArcsMV

/-- The unchanged frozen target, with exactly the two requested hypotheses. -/
theorem main (hmv : ArcsMV.MV) (hsob : ArcsMVPlan.Sob) : ArcsMV.MVpts := by
  intro N a T0 T pts hT hmem hsep
  let b : ℕ → ℂ := fun n => a n * (Complex.I * (Real.log (n : ℝ) : ℂ))
  let L : ℝ := Real.log (N : ℝ)
  let C : ℝ := T + 1 + 4 * (N : ℝ) * (1 + L)
  let E : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  have hL : 0 ≤ L := Real.log_natCast_nonneg N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg (fun n _ => sq_nonneg ‖a n‖)
  have hAB : T0 - 1/2 ≤ T0 + T + 1/2 := by linarith
  have hlen : T0 - 1/2 + (T + 1) = T0 + T + 1/2 := by ring
  have hF := continuous_dpoly N a
  have hG := continuous_dpoly N b
  have hIF : (∫ t in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N a t‖ ^ 2) ≤ C * E := by
    have h := hmv N a (T0 - 1/2) (T + 1) (by linarith)
    rw [hlen] at h
    exact h
  have hIG : (∫ t in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N b t‖ ^ 2) ≤
      L ^ 2 * (C * E) := by
    have h := hmv N b (T0 - 1/2) (T + 1) (by linarith)
    rw [hlen] at h
    calc
      _ ≤ C * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := h
      _ ≤ C * (L ^ 2 * E) := mul_le_mul_of_nonneg_left (derivative_energy N a) hC
      _ = _ := by ring
  have hcross : (∫ t in (T0 - 1/2)..(T0 + T + 1/2),
      ‖dpoly N a t‖ * ‖dpoly N b t‖) ≤ L * (C * E) := by
    exact (cauchy_interval _ _ hF hG _ _ hAB).trans
      (sqrt_product_bound _ _ (C * E) L (mul_nonneg hC hE) hL hIF hIG)
  let f : ℝ → ℝ := fun t => ‖dpoly N a t‖ ^ 2 + 2 * ‖dpoly N a t‖ * ‖dpoly N b t‖
  have hf : Continuous f := (hF.norm.pow 2).add ((continuous_const.mul hF.norm).mul hG.norm)
  have hfn : ∀ t, 0 ≤ f t := by intro t; dsimp [f]; positivity
  calc
    _ ≤ ∑ t ∈ pts, ∫ s in (t - 1/2)..(t + 1/2), f s := by
      apply Finset.sum_le_sum
      intro t ht
      exact hsob N a t
    _ ≤ ∫ s in (T0 - 1/2)..(T0 + T + 1/2), f s :=
      sum_half_integrals f hf hfn T0 T pts hT hmem hsep
    _ = (∫ s in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N a s‖ ^ 2) +
        2 * (∫ s in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N a s‖ * ‖dpoly N b s‖) := by
      dsimp [f]
      have hi1 : IntervalIntegrable (fun s => ‖dpoly N a s‖ ^ 2)
          MeasureTheory.volume (T0 - 1/2) (T0 + T + 1/2) :=
        (hF.norm.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => 2 * ‖dpoly N a s‖ * ‖dpoly N b s‖)
          MeasureTheory.volume (T0 - 1/2) (T0 + T + 1/2) :=
        ((continuous_const.mul hF.norm).mul hG.norm).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2]
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
    _ ≤ C * E + 2 * (L * (C * E)) := add_le_add hIF (mul_le_mul_of_nonneg_left hcross (by norm_num))
    _ = _ := by dsimp [C, E, L]; ring

end MVptsProof666
