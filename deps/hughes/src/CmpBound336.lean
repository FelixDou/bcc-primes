import CmpMeasure336

namespace Short336
open MeasureTheory Set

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

theorem cmpBound : Clean.CmpBound := by
  intro L A0 Y n hL _hA0 hY
  exact cmpBound_sharp L A0 Y n (by linarith) (by linarith)

end Short336
