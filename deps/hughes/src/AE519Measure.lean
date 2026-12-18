import RootEdgeArithmeticExpansion487

namespace AE519Measure
open Reg Count Dirty Matrix Engine
theorem measurable_dZ : Measurable dZ := by
  have h : dZ = fun x : ℝ => |x - ((⌊x + 1 / 2⌋ : ℤ) : ℝ)| := by
    funext x; unfold dZ; rw [round_eq]
  rw [h]
  have hc : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
  have hf : Measurable (fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ℝ)) :=
    hc.comp (Int.measurable_floor.comp (measurable_id.add_const _))
  exact continuous_abs.measurable.comp (measurable_id.sub hf)

theorem measurableSet_M1 (L A0 Y : ℝ) : MeasurableSet (M1 L A0 Y) := by
  have e : M1 L A0 Y = Set.Ici 0 ∩ Set.Iio 1 ∩ ⋃ kk : ℕ, ⋃ h : ℤ,
      ({θ : ℝ | 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1} ∩
        (fun θ : ℝ => dZ (θ - h / kk)) ⁻¹' Set.Iic (2 * L ^ A0 / Y)) := by
    ext θ
    simp only [M1, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_Iic, and_assoc]
  rw [e]
  refine (measurableSet_Ici.inter measurableSet_Iio).inter
    (MeasurableSet.iUnion fun kk => MeasurableSet.iUnion fun h => ?_)
  exact (MeasurableSet.const _).inter
    ((measurable_dZ.comp (measurable_id.sub_const _)) measurableSet_Iic)

theorem measurableSet_M1nu (L A0 Y : ℝ) (ν : ℤ) : MeasurableSet (M1nu L A0 Y ν) := by
  have e : M1nu L A0 Y ν =
      Set.Ici 0 ∩ Set.Iio 1 ∩ (fun θ : ℝ => Int.fract (-(ν : ℝ) * θ)) ⁻¹' M1 L A0 Y := by
    ext θ
    simp only [M1nu, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio,
      Set.mem_preimage, and_assoc]
  rw [e]
  exact (measurableSet_Ici.inter measurableSet_Iio).inter
    ((measurable_fract.comp (measurable_const.mul measurable_id)) (measurableSet_M1 L A0 Y))


end AE519Measure
