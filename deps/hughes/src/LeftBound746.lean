import ContourTools746

namespace ArcsMSLeft746
open Complex ArcsMSCore ArcsMSChain MeasureTheory

/-- The frozen shifted vertical-side estimate, from the frozen kernel bound. -/
theorem main (hK : KernelDom) : LeftBoundG := by
  intro G σ h y T B hσ hσ2 hh hh1 hy hT hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by linarith) hT)
  let A : ℝ := 16 * B * y ^ σ / h
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : Continuous (fun t : ℝ => A * (1 / (1 + t ^ 2))) := by
    apply Continuous.mul continuous_const
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => by positivity)
  have hpoint : ∀ t ∈ Set.Ioc (-T) T,
      ‖FG G h y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ A * (1 / (1 + t ^ 2)) := by
    intro t ht
    have hb := ArcsMSContour746.norm_fg_le hK hh hh1 hσ hσ2 hy
      (hB t ht.1.le ht.2)
    convert hb using 1
    dsimp [A]
    field_simp
  have hatan : Real.arctan T - Real.arctan (-T) ≤ Real.pi := by
    have hp := Real.arctan_lt_pi_div_two T
    have hm := Real.neg_pi_div_two_lt_arctan (-T)
    linarith
  unfold vertG
  calc
    _ ≤ ∫ t in -T..T, A * (1 / (1 + t ^ 2)) :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Filter.Eventually.of_forall hpoint) (hc.intervalIntegrable _ _)
    _ = A * (Real.arctan T - Real.arctan (-T)) := by
      rw [intervalIntegral.integral_const_mul, integral_one_div_one_add_sq]
    _ ≤ A * Real.pi := mul_le_mul_of_nonneg_left hatan hA
    _ = 16 * Real.pi * B * y ^ σ / h := by dsimp [A]; ring

end ArcsMSLeft746
