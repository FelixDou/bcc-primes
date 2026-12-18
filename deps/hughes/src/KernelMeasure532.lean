import RootEdgeKernelSums487

namespace KernelMeasure532
open MeasureTheory Set Metric
open scoped BigOperators

lemma dZ_mul_bound (θ : ℝ) (h : ℤ) (k : ℕ) (hk : k ≠ 0) :
    ‖(k : ℤ) • (θ : UnitAddCircle)‖ ≤ (k : ℝ) * Dirty.dZ (θ - h / k) := by
  have hh : (((h : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨h, by simp⟩
  have he : k • ((θ - h / k : ℝ) : UnitAddCircle) = k • (θ : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have he' : (k : ℝ) * (θ - h / k) = (k : ℝ) * θ - h := by
      field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk]
      <;> ring
    rw [he', AddCircle.coe_sub, hh, sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  calc
    ‖(k : ℤ) • (θ : UnitAddCircle)‖ = ‖k • ((θ - h / k : ℝ) : UnitAddCircle)‖ := by
      simpa only [natCast_zsmul] using congrArg norm he.symm
    _ ≤ (k : ℝ) * ‖((θ - h / k : ℝ) : UnitAddCircle)‖ := norm_nsmul_le
    _ = (k : ℝ) * Dirty.dZ (θ - h / k) := by rw [UnitAddCircle.norm_eq]; rfl

def arcPreimage (k : ℕ) (r : ℝ) : Set ℝ :=
  Ico 0 1 ∩ (fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
    closedBall 0 ((k : ℝ) * r)

lemma arcPreimage_subset (k : ℕ) (r : ℝ) : arcPreimage k r ⊆ Ico 0 1 := inter_subset_left

lemma measure_arcPreimage (k : ℕ) (hk : k ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (arcPreimage k r) ≤ 2 * k * r := by
  have hp := (Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle)
      (by exact_mod_cast hk : (k : ℤ) ≠ 0)).comp (AddCircle.measurePreserving_mk 1 0)
  have hm : MeasurableSet ((fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
      closedBall 0 ((k : ℝ) * r)) := measurableSet_closedBall.preimage hp.measurable
  have he := hp.measure_preimage
    (s := closedBall (0 : UnitAddCircle) ((k : ℝ) * r))
    measurableSet_closedBall.nullMeasurableSet
  simp only [zero_add] at he
  rw [← restrict_Ico_eq_restrict_Ioc] at he
  change (volume.restrict (Ico (0 : ℝ) 1))
      ((fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
        closedBall (0 : UnitAddCircle) ((k : ℝ) * r)) = _ at he
  rw [Measure.restrict_apply hm, inter_comm] at he
  change volume (arcPreimage k r) = _ at he
  rw [Measure.real, he, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  exact (min_le_right _ _).trans_eq (by ring)

lemma measure_M1_bound (L A0 Y : ℝ) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    volume.real (Dirty.M1 L A0 Y) ≤ 4 * L ^ (3 * A0) / Y := by
  classical
  let Q := L ^ A0
  let r := 2 * Q / Y
  let N := ⌊Q⌋₊
  let s := Finset.Icc 1 N
  have hQ : 0 ≤ Q := Real.rpow_nonneg hL _
  have hr : 0 ≤ r := by positivity
  have hs (k : ℕ) (hk : k ∈ s) : k ≠ 0 ∧ (k : ℝ) ≤ Q := by
    have hm := Finset.mem_Icc.mp hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hm.2
    exact ⟨by omega, hkN.trans (Nat.floor_le hQ)⟩
  have hsub : Dirty.M1 L A0 Y ⊆ ⋃ k ∈ s, arcPreimage k r := by
    rintro θ ⟨hθ0, hθ1, k, h, hk, hkQ, _hgcd, hd⟩
    have hk0 : k ≠ 0 := by omega
    have hks : k ∈ s := Finset.mem_Icc.mpr ⟨hk, (Nat.le_floor_iff' hk0).mpr hkQ⟩
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hks, ?_⟩⟩
    refine ⟨⟨hθ0, hθ1⟩, ?_⟩
    change dist ((k : ℤ) • (θ : UnitAddCircle)) 0 ≤ (k : ℝ) * r
    rw [dist_zero_right]
    exact (dZ_mul_bound θ h k hk0).trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k))
  have hunion : (⋃ k ∈ s, arcPreimage k r) ⊆ Ico 0 1 := by
    intro θ hθ
    rcases mem_iUnion.mp hθ with ⟨k, hθ⟩
    rcases mem_iUnion.mp hθ with ⟨_, hθ⟩
    exact hθ.1
  have hfin : volume (⋃ k ∈ s, arcPreimage k r) ≠ ⊤ :=
    measure_ne_top_of_subset hunion (by simp)
  calc
    volume.real (Dirty.M1 L A0 Y) ≤ volume.real (⋃ k ∈ s, arcPreimage k r) :=
      measureReal_mono hsub hfin
    _ ≤ ∑ k ∈ s, volume.real (arcPreimage k r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ s, 2 * Q * r := by
      apply Finset.sum_le_sum
      intro k hk
      exact (measure_arcPreimage k (hs k hk).1 r hr).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr (hs k hk).2) hr])
    _ = (N : ℝ) * (2 * Q * r) := by simp [s, Nat.card_Icc]
    _ ≤ Q * (2 * Q * r) := mul_le_mul_of_nonneg_right (Nat.floor_le hQ) (by positivity)
    _ = 4 * L ^ (3 * A0) / Y := by
      have he : L ^ (3 * A0) = Q ^ (3 : ℕ) := by
        rw [mul_comm (3 : ℝ), Real.rpow_mul hL]
        norm_num [Q]
      rw [he]
      dsimp [r]
      ring

lemma cmpBound_sharp (L A0 Y : ℝ) (n : ℤ) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    ‖Dirty.cmpM1 L A0 Y n‖ ≤ 4 * L ^ (3 * A0) / Y := by
  have hs : Dirty.M1 L A0 Y ⊆ Ico (0 : ℝ) 1 := fun _ h => ⟨h.1, h.2.1⟩
  have hfin : volume (Dirty.M1 L A0 Y) < ⊤ :=
    (measure_mono hs).trans_lt (by simp)
  calc
    ‖Dirty.cmpM1 L A0 Y n‖ ≤ 1 * volume.real (Dirty.M1 L A0 Y) := by
      unfold Dirty.cmpM1
      apply norm_setIntegral_le_of_norm_le_const hfin
      intro θ _
      simp [Complex.norm_exp]
    _ = volume.real (Dirty.M1 L A0 Y) := one_mul _
    _ ≤ 4 * L ^ (3 * A0) / Y := measure_M1_bound L A0 Y hL hY

end KernelMeasure532
