import Ford734Core

set_option maxHeartbeats 800000

namespace Ford734
open Complex Filter Topology Finset MeasureTheory

lemma series_difference {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s - (u : ℂ) ^ (-s) - riemannZeta s =
      ∑' n : ℕ, ((((n + 1 : ℕ) : ℂ) + u) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  have huS : HasSum (fun n : ℕ => ((n : ℂ) + u) ^ (-s))
      (HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s) := by
    simpa only [cpow_neg, one_div] using
      HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hu.le, hu1⟩ hs
  have huT := (hasSum_nat_add_iff' 1).mpr huS
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add] at huT
  have hzS : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) (riemannZeta s) := by
    simpa [cpow_neg, one_div, AddCircle.coe_period (1 : ℝ), HurwitzZeta.hurwitzZeta_zero] using
      HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := 1) (by constructor <;> norm_num) hs
  exact (huT.sub hzS).tsum_eq.symm

lemma bound_gt_one (hLR : ArcsMSPlan.LRight) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (σ t : ℝ) (hσ : 1 < σ) (ht : 3 ≤ t) :
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
      (u : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ 7 * Real.log (t + 2) + 2 + σ := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have ht0 : 0 ≤ t := by linarith
  let N : ℕ := ⌊t⌋₊ + 2
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNlo : t + 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one t
    dsimp [N]
    push_cast
    linarith
  have hNhi : (N : ℝ) ≤ t + 2 := by
    have := Nat.floor_le ht0
    dsimp [N]
    push_cast
    linarith
  have hlog : Real.log N ≤ Real.log (t + 2) := Real.log_le_log hNp hNhi
  have hz : ‖riemannZeta s‖ ≤ 5 * Real.log (t + 2) := by
    have h := hLR 1 (1 : DirichletCharacter ℂ 1) σ t hσ.le
      (by rw [abs_of_nonneg ht0]; linarith)
    simpa [DirichletCharacter.LFunction_modOne_eq, abs_of_nonneg ht0, s] using h
  have hd : ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s - (u : ℂ) ^ (-s) - riemannZeta s‖ ≤
      2 * (1 + Real.log N) + ‖s‖ * (N : ℝ)⁻¹ := by
    rw [series_difference hu hu1 (by simpa [hsre] using hσ)]
    exact shift_sum_bound hu.le hu1 (by simpa [hsre] using hσ.le) N hN1
  have hsn : ‖s‖ ≤ σ * (1 + t) := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [hsre, hsim, abs_of_pos (by linarith : 0 < σ), abs_of_nonneg ht0] at h
    nlinarith
  have htail : ‖s‖ * (N : ℝ)⁻¹ ≤ σ := by
    calc _ ≤ (σ * (1 + t)) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hsn (inv_nonneg.mpr hNp.le)
      _ ≤ (σ * (N : ℝ)) * (N : ℝ)⁻¹ := by
          gcongr
          linarith
      _ = σ := by field_simp
  have htri := norm_add_le
    (HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s - (u : ℂ) ^ (-s) - riemannZeta s)
    (riemannZeta s)
  rw [sub_add_cancel] at htri
  change ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s - (u : ℂ) ^ (-s)‖ ≤ _
  linarith

lemma bound_one (hLR : ArcsMSPlan.LRight) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (t : ℝ) (ht : 3 ≤ t) :
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) (((1 : ℝ) : ℂ) + (t : ℂ) * I) -
      (u : ℂ) ^ (-(((1 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ 7 * Real.log (t + 2) + 3 := by
  have hne : ((1 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hc : ContinuousAt (fun s : ℂ => HurwitzZeta.hurwitzZeta (u : UnitAddCircle) s -
      (u : ℂ) ^ (-s)) (((1 : ℝ) : ℂ) + (t : ℂ) * I) :=
    (HurwitzZeta.differentiableAt_hurwitzZeta _ hne).continuousAt.sub
      (continuousAt_id.neg.const_cpow (Or.inl hu0))
  have hlin : Tendsto (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * I) (𝓝[>] (1 : ℝ))
      (𝓝 (((1 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    ((continuous_ofReal.add continuous_const).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hg := (hc.tendsto.comp hlin).norm
  have hb : Tendsto (fun σ : ℝ => 7 * Real.log (t + 2) + 2 + σ) (𝓝[>] (1 : ℝ))
      (𝓝 (7 * Real.log (t + 2) + 3)) := by
    have hcont : Continuous (fun σ : ℝ => 7 * Real.log (t + 2) + 2 + σ) := by fun_prop
    simpa only [show 7 * Real.log (t + 2) + 2 + (1 : ℝ) = 7 * Real.log (t + 2) + 3 by ring]
      using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hg hb ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact bound_gt_one hLR hu hu1 σ t hσ ht

lemma log_shift {t : ℝ} (ht : 3 ≤ t) : Real.log (t + 2) ≤ Real.log t + 1 := by
  have htpos : 0 < t := by linarith
  have hx : 0 < 1 + 2 / t := by positivity
  have heq : t + 2 = t * (1 + 2 / t) := by field_simp
  rw [heq, Real.log_mul htpos.ne' hx.ne']
  have hlog := Real.log_le_sub_one_of_pos hx
  have hdiv : 2 / t ≤ 1 := (div_le_one htpos).mpr (by linarith)
  linarith

lemma scalar_comparison {y : ℝ} (hy : 1 ≤ y) (hy1000 : y ≤ 1000) :
    7 * y + 10 ≤ 71 * y ^ (2 / 3 : ℝ) := by
  have hy0 : 0 ≤ y := by linarith
  let r : ℝ := y ^ (1 / 3 : ℝ)
  have hr1 : 1 ≤ r := Real.one_le_rpow hy (by norm_num)
  have hr0 : 0 ≤ r := by linarith
  have hr3 : r ^ 3 = y := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    norm_num
  have hr2 : r ^ 2 = y ^ (2 / 3 : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    congr 1
    norm_num
  have hr10 : r ≤ 10 := by
    by_contra! h
    have hh : 0 < (r - 10) * (r ^ 2 + 10 * r + 100) :=
      mul_pos (by linarith) (by positivity)
    nlinarith
  have hp : 0 ≤ r * (r - 1) * (10 - r) :=
    mul_nonneg (mul_nonneg hr0 (by linarith)) (by linarith)
  have hq : 0 ≤ r * (10 - r) := mul_nonneg hr0 (by linarith)
  nlinarith

/-- The exact frozen FordHOne, with the closed LRight node as its only graph input. -/
theorem main (hLR : ArcsMSPlan.LRight) : ArcsMSPins.FordHOne := by
  intro u hu hu1 t ht htmax
  have hb := bound_one hLR hu hu1 t ht
  have hl := log_shift ht
  have hy : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hy1000 : Real.log t ≤ 1000 := by
    have h := Real.log_le_log (by linarith : 0 < t) htmax
    simpa only [Real.log_exp] using h
  have hs := scalar_comparison hy hy1000
  have hpow : 0 ≤ Real.log t ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  norm_num only [sub_self, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero,
    Real.rpow_zero, mul_one]
  linarith

end Ford734
