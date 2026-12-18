import ThmCofPlan

namespace CofLowRoot1162

open Dirty EngineEnd Finset

/-- `log (log x) ≥ 0` for `x ≥ e`. -/
theorem loglog_nonneg {x : ℝ} (hx : Real.exp 1 ≤ x) : 0 ≤ Real.log (Real.log x) := by
  apply Real.log_nonneg
  have h := Real.log_le_log (Real.exp_pos 1) hx
  rwa [Real.log_exp] at h

/-- `ThmCof.MainLow` from `ThmCofPlan.StartToBands` and `ThmCofPlan.MultMobType`. -/
theorem mainLow_of (hS : ThmCofPlan.StartToBands) (hM : ThmCofPlan.MultMobType) : ThmCof.MainLow := by
  intro h1 h2
  constructor
  · intro c κ θ A hc hθ hθ2 hκ hκθ hκ3 hA
    have h23 : 2 * θ + 3 * κ < 1 := by linarith
    obtain ⟨K0, hK0, Cflat0, hCf⟩ := h1 c κ θ A hc hκ hθ h23 hA
    refine ⟨K0, hK0, max Cflat0 0, fun Cflat hCflat ν hν => ?_⟩
    obtain ⟨C, x0, hx⟩ := hCf Cflat (le_trans (le_max_left _ _) hCflat) ν hν
    refine ⟨C, max x0 (Real.exp 1), fun x hx0 w1 X hXK ξ g hw1 _ hSB hξ hg hgp => ?_⟩
    have hw10 : 0 ≤ w1 := le_trans (mul_nonneg (le_trans (le_max_right _ _) hCflat)
      (loglog_nonneg (le_of_max_le_right hx0))) hw1
    obtain ⟨hB1, hB2, hB3, hB4⟩ := hS X c θ x w1 Cflat (by linarith) hw10 hw1 hSB
    exact hx x (le_of_max_le_left hx0) X hXK ξ g g hB1 hB2 hB3 hB4 hξ (hM x κ g hg hgp)
  · intro A hA
    obtain ⟨B, hB⟩ := h2 A hA
    refine ⟨B, fun c κ θ hc hθ hθ2 hκ hκθ hκ3 => ?_⟩
    have h23 : 2 * θ + 3 * κ < 1 := by linarith
    obtain ⟨K0, hK0, Cflat0, hCf⟩ := hB c κ θ hc hκ hθ h23
    refine ⟨K0, hK0, max Cflat0 0, fun Cflat hCflat ν hν => ?_⟩
    obtain ⟨C, x0, hx⟩ := hCf Cflat (le_trans (le_max_left _ _) hCflat) ν hν
    refine ⟨C, max x0 (Real.exp 1), fun x hx0 w1 X hXK ξ w hw1 _ hSB hξ hwB hwZ => ?_⟩
    have hw10 : 0 ≤ w1 := le_trans (mul_nonneg (le_trans (le_max_right _ _) hCflat)
      (loglog_nonneg (le_of_max_le_right hx0))) hw1
    obtain ⟨hB1, hB2, hB3, hB4⟩ := hS X c θ x w1 Cflat (by linarith) hw10 hw1 hSB
    exact hx x (le_of_max_le_left hx0) X hXK ξ w hB1 hB2 hB3 hB4 hξ hwB hwZ

end CofLowRoot1162
