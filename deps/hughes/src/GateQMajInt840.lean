import MajFoldPlan

/-!
unit. Proof of the frozen statement `ArcsFold.ArcsMJ.QMajIntegral` of MajFoldPlan.lean
(sha256 3e2b9a03577751cf...; graph node n26; the paper lines 889-892, step (1)).
The conclusion includes `IntegrableOn G (M1nu L A0 k.Y ν)`.

Route. `M1` is `[0,1)` intersected with a countable union over `kk : ℕ`, `h : ℤ` of
`{θ | P kk h} ∩ {θ | dZ (θ - h/kk) ≤ 2 L^A0/Y}`, with `dZ` measurable (`round x = ⌊x + 1/2⌋`);
`M1nu = [0,1) ∩ (θ ↦ fract (-νθ))⁻¹' M1`. `M1nu ⊆ [0,1]`, so every continuous function is integrable on it.
`G` is continuous (finite sums of exponentials). `QMaj = ∫_{M1nu} G` by pulling the integral of `cmpNu`
out of the six finite sums (`integral_finsetSum`, `integral_const_mul`). The two bounds are
`norm_setIntegral_le_of_norm_le_const`.
-/

namespace ArcsFold.Gate840Q

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory

/-- The distance to the nearest integer is measurable. -/
theorem dZ_meas840 : Measurable ArcsFold.Dirty.dZ := by
  have hr : (fun x : ℝ => ((round x : ℤ) : ℝ)) = fun x => ((⌊x + 1 / 2⌋ : ℤ) : ℝ) := by
    funext x; rw [round_eq]
  have hm : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
    rw [hr]
    exact (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.add_const _))
  unfold ArcsFold.Dirty.dZ
  exact (measurable_id.sub hm).abs

/-- `M1 L A0 Y` is Lebesgue measurable, for all real `L`, `A0`, `Y`. -/
theorem M1_meas840 (L A0 Y : ℝ) : MeasurableSet (ArcsFold.Dirty.M1 L A0 Y) := by
  have e : ArcsFold.Dirty.M1 L A0 Y = Set.Ico 0 1 ∩ ⋃ kk : ℕ, ⋃ h : ℤ,
      ({_θ : ℝ | 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1} ∩
        {θ : ℝ | ArcsFold.Dirty.dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}) := by
    ext θ
    simp only [ArcsFold.Dirty.M1, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_iUnion]
    constructor
    · rintro ⟨h0, h1, kk, h, hk1, hk2, hk3, hk4⟩
      exact ⟨⟨h0, h1⟩, kk, h, ⟨hk1, hk2, hk3⟩, hk4⟩
    · rintro ⟨⟨h0, h1⟩, kk, h, ⟨hk1, hk2, hk3⟩, hk4⟩
      exact ⟨h0, h1, kk, h, hk1, hk2, hk3, hk4⟩
  rw [e]
  refine measurableSet_Ico.inter (MeasurableSet.iUnion fun kk => MeasurableSet.iUnion fun h => ?_)
  exact (MeasurableSet.const _).inter
    (measurableSet_le (dZ_meas840.comp (measurable_id.sub_const _)) measurable_const)

/-- `M1nu L A0 Y ν` is Lebesgue measurable, for all real `L`, `A0`, `Y` and integer `ν`. -/
theorem M1nu_meas840 (L A0 Y : ℝ) (ν : ℤ) : MeasurableSet (M1nu L A0 Y ν) := by
  have e : M1nu L A0 Y ν =
      Set.Ico 0 1 ∩ (fun θ : ℝ => Int.fract (-(ν : ℝ) * θ)) ⁻¹' ArcsFold.Dirty.M1 L A0 Y := by
    ext θ
    simp only [M1nu, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage, and_assoc]
  rw [e]
  exact measurableSet_Ico.inter
    ((measurable_fract.comp (measurable_id.const_mul (-(ν : ℝ)))) (M1_meas840 L A0 Y))

theorem M1nu_in_Icc840 (L A0 Y : ℝ) (ν : ℤ) : M1nu L A0 Y ν ⊆ Set.Icc 0 1 :=
  fun _ hθ => ⟨hθ.1, hθ.2.1.le⟩

theorem qMajIntegral_holds : ArcsFold.ArcsMJ.QMajIntegral := by
  intro X k L A0 ν M N ξ α β G
  have hSm : MeasurableSet (M1nu L A0 k.Y ν) := M1nu_meas840 L A0 k.Y ν
  have hsub := M1nu_in_Icc840 L A0 k.Y ν
  have hfin : volume (M1nu L A0 k.Y ν) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    simp [Real.volume_Icc]
  have hint : ∀ f : ℝ → ℂ, Continuous f → Integrable f (volume.restrict (M1nu L A0 k.Y ν)) :=
    fun f hf => (hf.integrableOn_Icc).mono_set hsub
  have hGc : Continuous G := by
    simp only [G]
    fun_prop
  have hbdd : BddAbove ((fun θ => ‖G θ‖) '' M1nu L A0 k.Y ν) :=
    (isCompact_Icc.bddAbove_image hGc.norm.continuousOn).mono (Set.image_mono hsub)
  have hEq : QMaj X k L A0 ν M N ξ α β = ∫ θ in M1nu L A0 k.Y ν, G θ := by
    simp only [G]
    unfold ArcsFold.EngineHead.QMaj ArcsFold.EngineEnd.Hnu ArcsFold.Engine.cmpNu
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum]
    swap
    · intro a _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro b _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum]
    swap
    · intro m _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro kk _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun kk _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro r _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro s _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [integral_const_mul]
    ring
  refine ⟨hSm, hfin, hGc, hint G hGc, hbdd, hEq, ?_, ?_⟩
  · rw [hEq, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hfin
      (fun θ hθ => le_csSup hbdd (Set.mem_image_of_mem _ hθ))
  · intro B _ hB
    rw [hEq, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hfin hB

end ArcsFold.Gate840Q
