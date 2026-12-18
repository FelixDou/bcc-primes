import ContourTools746

namespace ArcsMSHoriz746
open Complex ArcsMSCore ArcsMSChain

/-- The frozen two-horizontal-side estimate; the height may have either sign. -/
theorem main (hK : KernelDom) : HorizBoundG := by
  intro G s1 al h y T B hs1 hsa hal hh hh1 hy hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s1 le_rfl hsa).1
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hden : 0 ≤ 16 / (h * (1 + T ^ 2)) := by positivity
  have hpoint : ∀ (t : ℝ), t ^ 2 = T ^ 2 →
      (∀ x, s1 ≤ x → x ≤ al → ‖G ((x : ℂ) + (t : ℂ) * I)‖ ≤ B) →
      ∀ x ∈ Set.uIoc s1 al,
        ‖FG G h y ((x : ℂ) + (t : ℂ) * I)‖ ≤
          B * y ^ al * (16 / (h * (1 + T ^ 2))) := by
    intro t ht hBt x hx
    rw [Set.uIoc_of_le hsa] at hx
    have hb := ArcsMSContour746.norm_fg_le hK hh hh1 (hs1.trans hx.1.le)
      (hx.2.trans hal) hy0 (hBt x hx.1.le hx.2)
    rw [ht] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy hx.2) hB0) hden)
  have hm := intervalIntegral.norm_integral_le_of_norm_le_const
    (hpoint (-T) (by ring) (fun x hx hxa => (hB x hx hxa).1))
  have hp := intervalIntegral.norm_integral_le_of_norm_le_const
    (hpoint T rfl (fun x hx hxa => (hB x hx hxa).2))
  rw [abs_of_nonneg (sub_nonneg.mpr hsa)] at hm hp
  unfold horizG
  calc
    _ ≤ ‖∫ x in s1..al, FG G h y ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
        ‖∫ x in s1..al, FG G h y ((x : ℂ) + (T : ℂ) * I)‖ := norm_sub_le _ _
    _ ≤ (B * y ^ al * (16 / (h * (1 + T ^ 2)))) * (al - s1) +
        (B * y ^ al * (16 / (h * (1 + T ^ 2)))) * (al - s1) := add_le_add hm hp
    _ = 32 * (al - s1) * B * y ^ al / (h * (1 + T ^ 2)) := by ring

end ArcsMSHoriz746
