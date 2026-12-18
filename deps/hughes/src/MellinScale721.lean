import MsPlan

namespace MellinWork721
open Finset Complex

theorem scale : ArcsMSPlan.Scale := by
  intro hmstt δ B C A hδ hB hC hA
  let R : ℝ := 1 + 2 * (C + 1) / δ
  have hfrac : 0 < 2 * (C + 1) / δ := div_pos (by linarith) hδ
  have hR1 : 1 ≤ R := by dsimp [R]; linarith
  have hR : 0 < R := by linarith
  have hα : 0 < 1 / R := one_div_pos.mpr hR
  have hα1 : 1 / R ≤ 1 := (div_le_one hR).mpr hR1
  have hRE : C + 1 ≤ (δ / 2) * R := by
    dsimp [R]
    field_simp
    nlinarith
  let E : ℝ := max A B
  have hE : 0 < E := hA.trans_le (le_max_left _ _)
  obtain ⟨K, X0, h⟩ := hmstt (1 / R) E hα hα1 hE
  refine ⟨max K 0, max X0 (Real.exp 1), ?_⟩
  intro x hx H hHlo hHhi q χ hq hqB t ht a b ha hb
  have hxe : Real.exp 1 ≤ x := (le_max_right X0 (Real.exp 1)).trans hx
  have hx1 : 1 ≤ x := (by linarith [Real.exp_one_gt_two] : (1 : ℝ) ≤ Real.exp 1).trans hxe
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx1
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hH : 0 < H := (Real.rpow_pos_of_pos hx0 (δ / 2)).trans_le hHlo
  have hXR : x ^ (C + 1) ≤ H ^ R := by
    calc
      _ ≤ x ^ ((δ / 2) * R) := Real.rpow_le_rpow_of_exponent_le hx1 hRE
      _ = (x ^ (δ / 2)) ^ R := Real.rpow_mul hx0.le _ _
      _ ≤ H ^ R := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hHlo hR.le
  have hxX : x ≤ H ^ R := by
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (C + 1) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ H ^ R := hXR
  have hX0 : X0 ≤ H ^ R := ((le_max_left X0 (Real.exp 1)).trans hx).trans hxX
  have hlogX : Real.log x ≤ Real.log (H ^ R) := Real.log_le_log hx0 hxX
  have hqE : (q : ℝ) ≤ Real.log (H ^ R) ^ E := by
    calc
      _ ≤ Real.log x ^ B := hqB
      _ ≤ Real.log x ^ E := Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
      _ ≤ Real.log (H ^ R) ^ E :=
        Real.rpow_le_rpow (by linarith) hlogX hE.le
  have htX : |-t| ≤ H ^ R := by
    rw [abs_neg]
    exact ht.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hXR)
  have hscale : (H ^ R) ^ (1 / R) = H := by
    rw [← Real.rpow_mul hH.le]
    have heq : R * (1 / R) = 1 := by field_simp
    rw [heq, Real.rpow_one]
  have hhalf : (H ^ R) ^ ((1 / R) / 2) = H ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hH.le]
    congr 1
    field_simp
  have hsave : Real.log (H ^ R) ^ (-E) ≤ Real.log x ^ (-A) := by
    calc
      _ ≤ Real.log x ^ (-E) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hlogX (by linarith)
      _ ≤ Real.log x ^ (-A) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (le_max_left _ _))
  have h' := h (H ^ R) hX0 q χ hq hqE (-t) htX a b
    (by simpa only [hscale] using ha) (by simpa only [hscale] using hb)
  rw [hhalf] at h'
  calc
    _ ≤ K * H ^ (1 / 2 : ℝ) * Real.log (H ^ R) ^ (-E) := h'
    _ ≤ max K 0 * H ^ (1 / 2 : ℝ) * Real.log (H ^ R) ^ (-E) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hH.le _))
        (Real.rpow_nonneg (by linarith) _)
    _ ≤ max K 0 * H ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_left hsave (by positivity)

end MellinWork721
