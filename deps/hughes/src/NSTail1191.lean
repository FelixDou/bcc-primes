import NoShiuPlan

/-!
# NSTail1191: `NoShiuPlan.BandTailNS` from `CofTII.TailSum` and `NoShiuPlan.FullRange` (local build only)

Adapted from Cofactor's Link991.lean (41 lines): the call of `BandShiu` (with `ShiuTau3`) at
`Y = H = x` is replaced by `FullRange`; the exponent 7 becomes 15. Uses exactly TailSum, FullRange.
-/

namespace NSTail1191

open Finset CofTII

theorem bandTailNS_of (hTS : CofTII.TailSum) (hFR : NoShiuPlan.FullRange) : NoShiuPlan.BandTailNS := by
  intro c θ Cp K0 fa hc _hθ _hθ1 hfa Cflat _hCf ν _hν
  obtain ⟨C, x0, hB⟩ := hFR fa ν hfa
  refine ⟨max C 0, max (max x0 (|(ν : ℝ)| + 2)) (Real.exp 1), le_max_right _ _, ?_⟩
  intro x hx X _hXK ξ γ f g hBand hξ hγ hfg
  have hx' := hx
  rw [max_le_iff, max_le_iff] at hx'
  obtain ⟨⟨hx0, hxν⟩, hxe⟩ := hx'
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx1 : 1 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hH : 0 < Real.log x ^ Cp := Real.rpow_pos_of_pos hL _
  have hfaR : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
  have hpos : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 0 < (fa : ℤ) * (n : ℤ) + ν := by
    intro n hn
    have hn := (Finset.mem_Ioc.1 hn).1
    have hnx : x < (n : ℝ) := by
      have := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h3 : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
    have h4 : (n : ℝ) ≤ (fa : ℝ) * (n : ℝ) := by nlinarith
    have : (0 : ℝ) < (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by linarith
    exact_mod_cast this
  have h1 := hTS X ξ γ fa ν x (Real.log x ^ Cp) f g hH hξ hγ hpos hfg
  have h2 := hB x hx0 c θ Cflat X hc hBand
  calc _ ≤ _ := h1
    _ ≤ (C * x * Real.log x ^ (15 : ℝ)) / Real.log x ^ Cp := div_le_div_of_nonneg_right h2 hH.le
    _ = C * x * Real.log x ^ (15 - Cp) := by rw [Real.rpow_sub hL]; ring
    _ ≤ max C 0 * x * Real.log x ^ (15 - Cp) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith))
          (Real.rpow_nonneg hL.le _)

end NSTail1191
