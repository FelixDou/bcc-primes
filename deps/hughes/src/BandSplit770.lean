import ArcL2Plan

/-! unit audit: ArcsALPlan.BandSplit (n23) holds with no hypothesis beyond 0 ≤ R (which it does not
even need). Ps is NOT continuous when 0 ∈ Pset ((0:ℂ)^(s*I) is 1 at s = 0 and 0 elsewhere), so the proof
uses measurability plus a global bound, not continuity. Local check only, not a gate submission. -/

namespace Audit770Band

open ArcsMV ArcsAL MeasureTheory

lemma norm_nat_cpow_le_one (n : ℕ) (s : ℝ) : ‖(n : ℂ) ^ ((s : ℂ) * Complex.I)‖ ≤ 1 := by
  have h := Complex.norm_cpow_le (n : ℂ) ((s : ℂ) * Complex.I)
  simpa [Complex.natCast_arg] using h

lemma norm_dpoly_le (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖dpoly N a t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := by
  unfold dpoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_cpow_le_one n t)

lemma norm_Ps_le (P : ℝ) (Pset : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) :
    ‖Ps P Pset w t‖ ≤ ‖((P : ℂ))⁻¹‖ * ∑ p ∈ Pset, ‖w p‖ := by
  unfold Ps
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
    (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_cpow_le_one p t)

lemma measurable_dpoly (N : ℕ) (a : ℕ → ℂ) : Measurable (fun t : ℝ => dpoly N a t) := by
  unfold dpoly
  fun_prop

lemma measurable_Ps (P : ℝ) (Pset : Finset ℕ) (w : ℕ → ℂ) (u : ℝ) :
    Measurable (fun t : ℝ => Ps P Pset w (t + u)) := by
  unfold Ps
  fun_prop

/-- The abstract split: bounded measurable F, measurable G, any threshold h. -/
lemma split_aux (R h : ℝ) (G F : ℝ → ℝ) (hG : Measurable G) (hF : Measurable F) (B : ℝ)
    (hB : ∀ t, ‖F t‖ ≤ B) :
    (∫ t in (-R)..R, F t) =
      (∫ t in (-R)..R, if G t ≤ h then F t else 0) + (∫ t in (-R)..R, if h < G t then F t else 0) := by
  have hi1 : IntervalIntegrable (fun t => if G t ≤ h then F t else 0) volume (-R) R := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const ?_ ?_
    · exact (Measurable.ite (measurableSet_le hG measurable_const) hF measurable_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      dsimp only
      split_ifs
      · exact hB t
      · simpa using (norm_nonneg (F t)).trans (hB t)
  have hi2 : IntervalIntegrable (fun t => if h < G t then F t else 0) volume (-R) R := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const ?_ ?_
    · exact (Measurable.ite (measurableSet_lt measurable_const hG) hF measurable_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      dsimp only
      split_ifs
      · exact hB t
      · simpa using (norm_nonneg (F t)).trans (hB t)
  rw [← intervalIntegral.integral_add hi1 hi2]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases hc : G t ≤ h
  · simp [hc, not_lt.mpr hc]
  · simp [hc, lt_of_not_ge hc]

theorem bandSplit : ArcsALPlan.BandSplit := by
  intro R h M N P u q s0 χm χk Pset w α β _hR
  have hMal : Measurable (fun t : ℝ => Mal M q s0 χm α t) := by
    unfold Mal
    exact (measurable_dpoly _ _).const_mul _
  have hNbe : Measurable (fun t : ℝ => Nbe N q χk β t) := by
    unfold Nbe
    exact (measurable_dpoly _ _).const_mul _
  have hPs := measurable_Ps P Pset w u
  refine split_aux R h (fun t => ‖Ps P Pset w (t + u)‖)
    (fun t => ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2)
    hPs.norm (((hPs.norm.pow_const 2).mul (hMal.norm.pow_const 2)).mul (hNbe.norm.pow_const 2))
    ((‖((P : ℂ))⁻¹‖ * ∑ p ∈ Pset, ‖w p‖) ^ 2 *
      (‖((M : ℂ))⁻¹‖ * ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ‖(if s0 ∣ n ∧ Nat.Coprime (n / s0) q then α n * χm (n / s0 : ℕ) else 0)‖) ^ 2 *
      (‖((N : ℂ))⁻¹‖ * ∑ k ∈ Finset.Icc 1 ⌊2 * N⌋₊, ‖β k * χk k‖) ^ 2) ?_
  intro t
  have b1 := norm_Ps_le P Pset w (t + u)
  have b2 : ‖Mal M q s0 χm α t‖ ≤ ‖((M : ℂ))⁻¹‖ * ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ‖(if s0 ∣ n ∧ Nat.Coprime (n / s0) q then α n * χm (n / s0 : ℕ) else 0)‖ := by
    unfold Mal
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_dpoly_le _ _ _) (norm_nonneg _)
  have b3 : ‖Nbe N q χk β t‖ ≤ ‖((N : ℂ))⁻¹‖ * ∑ k ∈ Finset.Icc 1 ⌊2 * N⌋₊, ‖β k * χk k‖ := by
    unfold Nbe
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_dpoly_le _ _ _) (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr

end Audit770Band
