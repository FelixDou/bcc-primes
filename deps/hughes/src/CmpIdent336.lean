import CleanPieces
import C2Char

namespace Short336
open MeasureTheory Set

lemma measurable_dZ : Measurable Dirty.dZ := by
  change Measurable (fun x : ℝ => |x - (round x : ℝ)|)
  simp only [round_eq]
  exact (measurable_id.sub
    ((measurable_of_countable ((↑) : ℤ → ℝ)).comp
      (Int.measurable_floor.comp (measurable_id.add measurable_const)))).abs

lemma measurable_M1 (L A0 Y : ℝ) : MeasurableSet (Dirty.M1 L A0 Y) := by
  simp only [Dirty.M1, setOf_and, setOf_exists]
  refine measurableSet_Ici.inter (measurableSet_Iio.inter ?_)
  refine MeasurableSet.iUnion (fun kk => MeasurableSet.iUnion (fun h => ?_))
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter
      (measurableSet_le (measurable_dZ.comp (measurable_id.sub measurable_const))
        measurable_const)))

lemma M1_subset (L A0 Y : ℝ) : Dirty.M1 L A0 Y ⊆ Ico 0 1 :=
  fun _ h => ⟨h.1, h.2.1⟩

lemma char_eq (n : ℤ) :
    (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))) =
      fun θ => CleanC2.e (θ * (n : ℝ)) := by
  funext θ
  simp only [CleanC2.e, Complex.ofReal_mul, Complex.ofReal_intCast]
  congr 1
  ring

theorem cmpIdent : Clean.CmpIdent := by
  intro L A0 Y n
  have hf : IntegrableOn
      (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)))
      (Ico 0 1) := by
    apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ico_subset_Icc_self
    fun_prop
  rw [setIntegral_sdiff (measurable_M1 L A0 Y) hf (M1_subset L A0 Y)]
  unfold Dirty.cmpM1
  rw [char_eq, C2P.integral_char]

end Short336
