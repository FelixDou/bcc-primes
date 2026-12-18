import HeadArcs632

namespace HeadHnu632
open MeasureTheory Set Metric
open scoped BigOperators

private def nuArc (ν : ℤ) (q : ℕ) (r : ℝ) : Set ℝ :=
  Ico 0 1 ∩ (fun θ : ℝ => (-(q : ℤ) * ν) • (θ : UnitAddCircle)) ⁻¹'
    closedBall 0 ((q : ℝ) * r)

private lemma nuArc_measure (ν : ℤ) (hν : ν ≠ 0) (q : ℕ) (hq : q ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) : volume.real (nuArc ν q r) ≤ 2 * q * r := by
  have hn : -(q : ℤ) * ν ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hq)) hν
  have hp := (Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle) hn).comp
    (AddCircle.measurePreserving_mk 1 0)
  have hm : MeasurableSet ((fun θ : ℝ => (-(q : ℤ) * ν) • (θ : UnitAddCircle)) ⁻¹'
      closedBall 0 ((q : ℝ) * r)) := measurableSet_closedBall.preimage hp.measurable
  have he := hp.measure_preimage
    (s := closedBall (0 : UnitAddCircle) ((q : ℝ) * r))
    measurableSet_closedBall.nullMeasurableSet
  simp only [zero_add] at he
  rw [← restrict_Ico_eq_restrict_Ioc] at he
  change (volume.restrict (Ico (0 : ℝ) 1))
      ((fun θ : ℝ => (-(q : ℤ) * ν) • (θ : UnitAddCircle)) ⁻¹'
        closedBall (0 : UnitAddCircle) ((q : ℝ) * r)) = _ at he
  rw [Measure.restrict_apply hm, inter_comm] at he
  change volume (nuArc ν q r) = _ at he
  rw [Measure.real, he, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  exact (min_le_right _ _).trans_eq (by ring)

lemma measure_M1nu_bound (L A0 Y : ℝ) (ν : ℤ) (hν : ν ≠ 0) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    volume.real (Engine.M1nu L A0 Y ν) ≤ 4 * L ^ (3 * A0) / Y := by
  classical
  let Q := L ^ A0
  let r := 2 * Q / Y
  let N := ⌊Q⌋₊
  let s := Finset.Icc 1 N
  have hQ : 0 ≤ Q := Real.rpow_nonneg hL _
  have hr : 0 ≤ r := by positivity
  have hs (q : ℕ) (hq : q ∈ s) : q ≠ 0 ∧ (q : ℝ) ≤ Q := by
    have hm := Finset.mem_Icc.mp hq
    have hqN : (q : ℝ) ≤ N := by exact_mod_cast hm.2
    exact ⟨by omega, hqN.trans (Nat.floor_le hQ)⟩
  have hsub : Engine.M1nu L A0 Y ν ⊆ ⋃ q ∈ s, nuArc ν q r := by
    rintro θ ⟨hθ0, hθ1, hx0, hx1, q, h, hq, hqQ, _hgcd, hd⟩
    have hq0 : q ≠ 0 := by omega
    have hqs : q ∈ s := Finset.mem_Icc.mpr ⟨hq, (Nat.le_floor_iff' hq0).mpr hqQ⟩
    refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqs, ?_⟩⟩
    refine ⟨⟨hθ0, hθ1⟩, ?_⟩
    change dist ((-(q : ℤ) * ν) • (θ : UnitAddCircle)) 0 ≤ (q : ℝ) * r
    rw [dist_zero_right]
    have he : (q : ℤ) • ((Int.fract (-(ν : ℝ) * θ) : ℝ) : UnitAddCircle) =
        (-(q : ℤ) * ν) • (θ : UnitAddCircle) := by
      rw [AddCircle.coe_fract, ← AddCircle.coe_zsmul, zsmul_eq_mul]
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [← he]
    exact (HeadArcs632.dZ_mul_bound (Int.fract (-(ν : ℝ) * θ)) h q hq0).trans
      (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q))
  have hunion : (⋃ q ∈ s, nuArc ν q r) ⊆ Ico 0 1 := by
    intro θ hθ
    rcases mem_iUnion.mp hθ with ⟨q, hθ⟩
    rcases mem_iUnion.mp hθ with ⟨_, hθ⟩
    exact hθ.1
  have hfin : volume (⋃ q ∈ s, nuArc ν q r) ≠ ⊤ :=
    measure_ne_top_of_subset hunion (by simp)
  calc
    volume.real (Engine.M1nu L A0 Y ν) ≤ volume.real (⋃ q ∈ s, nuArc ν q r) :=
      measureReal_mono hsub hfin
    _ ≤ ∑ q ∈ s, volume.real (nuArc ν q r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ s, 2 * Q * r := by
      apply Finset.sum_le_sum
      intro q hq
      exact (nuArc_measure ν hν q (hs q hq).1 r hr).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr (hs q hq).2) hr])
    _ = (N : ℝ) * (2 * Q * r) := by simp [s, Nat.card_Icc]
    _ ≤ Q * (2 * Q * r) := mul_le_mul_of_nonneg_right (Nat.floor_le hQ) (by positivity)
    _ = 4 * L ^ (3 * A0) / Y := by
      have he : L ^ (3 * A0) = Q ^ (3 : ℕ) := by
        rw [mul_comm (3 : ℝ), Real.rpow_mul hL]
        norm_num [Q]
      rw [he]
      dsimp [r]
      ring

lemma cmpNu_bound (L A0 Y : ℝ) (ν n : ℤ) (hν : ν ≠ 0) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    ‖Engine.cmpNu L A0 Y ν n‖ ≤ 4 * L ^ (3 * A0) / Y := by
  have hs : Engine.M1nu L A0 Y ν ⊆ Ico (0 : ℝ) 1 := fun _ h => ⟨h.1, h.2.1⟩
  have hfin : volume (Engine.M1nu L A0 Y ν) < ⊤ :=
    (measure_mono hs).trans_lt (by simp)
  calc
    ‖Engine.cmpNu L A0 Y ν n‖ ≤ 1 * volume.real (Engine.M1nu L A0 Y ν) := by
      unfold Engine.cmpNu
      apply norm_setIntegral_le_of_norm_le_const hfin
      intro θ _
      simp [Complex.norm_exp]
    _ = volume.real (Engine.M1nu L A0 Y ν) := one_mul _
    _ ≤ 4 * L ^ (3 * A0) / Y := measure_M1nu_bound L A0 Y ν hν hL hY

theorem main : EngineHeadPlan.HnuBound := by
  intro k L A0 ψm T0 ν t a b hν hL hY hψ hsupport
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  constructor
  · unfold EngineEnd.Hnu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hψ _) (cmpNu_bound L A0 k.Y ν _ hν hL hY.le)
      (norm_nonneg _) (le_trans (abs_nonneg _) (hψ 0))
  · intro ht
    have habs : |-(t : ℝ) / k.Y / (ν : ℝ)| = |(t : ℝ)| / (k.Y * |(ν : ℝ)|) := by
      rw [abs_div, abs_div, abs_neg, abs_of_pos hY, div_div]
    have harg : T0 < |-(t : ℝ) / k.Y / (ν : ℝ)| := by
      rw [habs, lt_div_iff₀ (mul_pos hY (abs_pos.mpr hνR))]
      nlinarith [ht]
    unfold EngineEnd.Hnu
    rw [hsupport _ (by simpa only [neg_div] using harg)]
    simp

end HeadHnu632
