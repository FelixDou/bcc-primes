import MuCauchy927
namespace MuCauchy927
open Finset MeasureTheory
open scoped Topology

noncomputable def PF (A x : ℝ) : ℝ := Real.log x ^ (-A)
noncomputable def Pp (A x : ℝ) : ℝ := A * Real.log x ^ (-A - 1) / x

lemma PF_deriv {A u : ℝ} (hu : 2 ≤ u) : HasDerivAt (PF A) (-Pp A u) u := by
  have hu0 : 0 < u := by linarith
  have hL : 0 < Real.log u := Real.log_pos (by linarith)
  have hd := (Real.hasDerivAt_log hu0.ne').rpow_const (p := -A) (Or.inl hL.ne')
  convert hd using 1
  · rfl
  · dsimp [Pp]
    ring

lemma Pp_cont (A : ℝ) {t T : ℝ} (ht : 2 ≤ t) : ContinuousOn (Pp A) (Set.Icc t T) := by
  intro u hu
  have hu0 : 0 < u := by linarith [hu.1]
  have hL : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_const.mul ((Real.continuousAt_log hu0.ne').rpow_const
    (Or.inl hL.ne'))).div continuousAt_id hu0.ne'

lemma pnt_scalar {A L : ℝ} (hA : 0 < A) (hL : Real.log 2 ≤ L) :
    (1 + L) * L ^ (-(A + 2)) ≤
      ((1 + Real.log 2) / (Real.log 2) ^ 2) * L ^ (-A) ∧
    (1 + L) * L ^ (-(A + 2)) ≤
      ((1 + 1 / Real.log 2) / A) * (A * L ^ (-A - 1)) := by
  have hh : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hL0 : 0 < L := hh.trans_le hL
  have hpow : L ^ (-(A + 2)) = L ^ (-A) / L ^ 2 := by
    rw [show -(A + 2) = -A - (2 : ℝ) by ring, Real.rpow_sub hL0, Real.rpow_two]
  have hpow1 : L ^ (-A - 1) = L ^ (-A) / L := by
    rw [Real.rpow_sub hL0, Real.rpow_one]
  rw [hpow, hpow1]
  have h_inv : 1 / L ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hh hL
  have h_inv2 : 1 / L ^ 2 ≤ 1 / (Real.log 2) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hh) (pow_le_pow_left₀ hh.le hL 2)
  have hp0 : 0 ≤ L ^ (-A) := (Real.rpow_pos_of_pos hL0 _).le
  constructor
  · have hscalar : (1 + L) / L ^ 2 ≤ (1 + Real.log 2) / (Real.log 2) ^ 2 := by
      calc
        (1 + L) / L ^ 2 = 1 / L ^ 2 + 1 / L := by field_simp <;> ring
        _ ≤ 1 / (Real.log 2) ^ 2 + 1 / Real.log 2 := add_le_add h_inv2 h_inv
        _ = (1 + Real.log 2) / (Real.log 2) ^ 2 := by field_simp <;> ring
    convert mul_le_mul_of_nonneg_right hscalar hp0 using 1 <;> ring
  · have hscalar : (1 + L) / L ≤ 1 + 1 / Real.log 2 := by
      calc
        (1 + L) / L = 1 + 1 / L := by field_simp <;> ring
        _ ≤ 1 + 1 / Real.log 2 := by linarith
    have h := mul_le_mul_of_nonneg_right hscalar (div_nonneg hp0 hL0.le)
    convert h using 1 <;> field_simp <;> ring

theorem pnt_weights (hP : ArcsMS.MuPNT) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ t T : ℝ, 2 ≤ t → t ≤ T → ∀ j : Bool,
      |(∑ n ∈ Icc 1 ⌊T⌋₊, w j n * mu n) -
        ∑ n ∈ Icc 1 ⌊t⌋₊, w j n * mu n| ≤ C * PF A t := by
  obtain ⟨C, hC⟩ := hP (A + 2) (by linarith)
  let D := max C 0
  let k0 : ℝ := (1 + Real.log 2) / (Real.log 2) ^ 2
  let k1 : ℝ := (1 + 1 / Real.log 2) / A
  have hh : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := le_max_right _ _
  have hk0 : 0 ≤ k0 := by dsimp [k0]; positivity
  have hk1 : 0 ≤ k1 := by dsimp [k1]; positivity
  refine ⟨2 * (D * (k0 + k1)), ?_⟩
  intro t T ht htT j
  apply rate_weights (D := D) (r := fun u => Real.log u ^ (-(A + 2)))
    (p := Pp A) (hF := fun u hu => PF_deriv hu) (hp := fun t T ht => Pp_cont A ht) ?_ ?_ ?_ ht htT j
  · intro u hu
    have hu0 : 0 ≤ u := by linarith
    have hpow : 0 ≤ Real.log u ^ (-(A + 2)) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    exact (hC u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hu0) hpow)
  · intro u hu
    have hL : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
    have hs := (pnt_scalar hA hL).1
    have hF0 : 0 ≤ PF A u := Real.rpow_nonneg (hh.le.trans hL) _
    calc
      D * (1 + Real.log u) * Real.log u ^ (-(A + 2)) ≤ D * (k0 * PF A u) := by
        simpa only [PF, k0, mul_assoc] using mul_le_mul_of_nonneg_left hs hD
      _ ≤ (D * (k0 + k1)) * PF A u := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hk1) hD) hF0
  · intro u hu
    have hu0 : 0 < u := by linarith
    have hL : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
    have hs := (pnt_scalar hA hL).2
    have hq0 : 0 ≤ A * Real.log u ^ (-A - 1) := mul_nonneg hA.le
      (Real.rpow_nonneg (hh.le.trans hL) _)
    calc
      D * (1 + Real.log u) * Real.log u ^ (-(A + 2)) ≤
          D * (k1 * (A * Real.log u ^ (-A - 1))) := by
        simpa only [k1, mul_assoc] using mul_le_mul_of_nonneg_left hs hD
      _ ≤ (D * (k0 + k1)) * (A * Real.log u ^ (-A - 1)) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hk0) hD) hq0
      _ = (D * (k0 + k1)) * Pp A u * u := by
        dsimp [Pp]
        field_simp

end MuCauchy927
