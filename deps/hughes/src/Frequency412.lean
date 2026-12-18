import EngineBParts

namespace EngineBProof412
open MeasureTheory Set Dirty

/-- Exact equality, strengthening the frozen upper bound at every real radius. -/
theorem frequency_measure (n : ℤ) (hn : n ≠ 0) (δ : ℝ) :
    volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((n : ℝ) * r) ≤ δ} =
      ENNReal.ofReal (min 1 (2 * δ)) := by
  let f : ℝ → UnitAddCircle := fun r => n • (r : UnitAddCircle)
  have hmp : MeasurePreserving f (volume.restrict (Ico 0 1)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    exact (Measure.measurePreserving_zsmul volume hn).comp
      (by simpa using (AddCircle.measurePreserving_mk (1 : ℝ) 0))
  have hevent : f ⁻¹' Metric.closedBall (0 : UnitAddCircle) δ ∩ Ico 0 1 =
      {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((n : ℝ) * r) ≤ δ} := by
    ext r
    simp only [mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right,
      f, ← AddCircle.coe_zsmul, zsmul_eq_mul, UnitAddCircle.norm_eq,
      mem_Ico, mem_ofPred_eq, dZ]
    tauto
  have hm := hmp.measure_preimage (s := Metric.closedBall (0 : UnitAddCircle) δ)
    measurableSet_closedBall.nullMeasurableSet
  rw [Measure.restrict_apply' measurableSet_Ico, hevent] at hm
  exact hm.trans (AddCircle.volume_closedBall (1 : ℝ) δ)

theorem oneFrequency : EngineBParts.OneFrequency := by
  intro n hn δ
  refine ⟨(frequency_measure n hn δ).le, ?_⟩
  intro hδ
  rw [frequency_measure n hn δ, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * δ)]
  exact ENNReal.ofReal_one

end EngineBProof412
