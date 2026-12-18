import RootEdgeBadRegularity487
import RootEdgeBadPullback487

namespace Pullback528
open MeasureTheory Set Dirty Engine RootEdge487

theorem circle_event (h96 : BadRegularity) (X : Data) (k : Kern) (G : Finset (Site X)) :
    ∃ S : Set UnitAddCircle, MeasurableSet S ∧
      ∀ r : ℝ, ((r : UnitAddCircle) ∈ S ↔ bad X k G r) := by
  obtain ⟨hmeas, hper⟩ := h96 X k G
  have hlift : ∀ r : ℝ, (r : UnitAddCircle) ∈ (fun b : ℝ => (b : UnitAddCircle)) '' {b | bad X k G b}
      ↔ bad X k G r := by
    intro r
    constructor
    · rintro ⟨b, hb, hbr⟩
      have h := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).1 hbr
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      have : r = b + (m : ℝ) := by
        have : (m : ℝ) = -b + r := by simpa using hm
        linarith
      rw [this, hper]
      exact hb
    · intro hr
      exact ⟨r, hr, rfl⟩
  refine ⟨(fun b : ℝ => (b : UnitAddCircle)) '' {b | bad X k G b}, ?_, hlift⟩
  have hpre : (fun b : ℝ => (b : UnitAddCircle)) ⁻¹'
      ((fun b : ℝ => (b : UnitAddCircle)) '' {b | bad X k G b}) = {b | bad X k G b} := by
    ext r
    exact hlift r
  change MeasurableSet ((fun b : ℝ => (b : UnitAddCircle)) ⁻¹'
      ((fun b : ℝ => (b : UnitAddCircle)) '' {b | bad X k G b}))
  rw [hpre]
  exact hmeas

theorem badPullback (h96 : BadRegularity) : BadPullback := by
  intro X k G ν hν
  obtain ⟨S, hS, hlift⟩ := circle_event h96 X k G
  have hq : MeasurePreserving (fun r : ℝ => (r : UnitAddCircle))
      (volume.restrict (Ico (0 : ℝ) 1)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa using (AddCircle.measurePreserving_mk (1 : ℝ) 0)
  have hf : MeasurePreserving (fun r : ℝ => (-ν) • (r : UnitAddCircle))
      (volume.restrict (Ico (0 : ℝ) 1)) volume :=
    (Measure.measurePreserving_zsmul volume (neg_ne_zero.mpr hν)).comp hq
  have hm := hf.measure_preimage hS.nullMeasurableSet
  have hb := hq.measure_preimage hS.nullMeasurableSet
  rw [Measure.restrict_apply' measurableSet_Ico] at hm hb
  have e1 : (fun r : ℝ => (-ν) • (r : UnitAddCircle)) ⁻¹' S ∩ Ico 0 1 =
      {r | r ∈ Ico (0 : ℝ) 1 ∧ badRoot X k ν G r} := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, badRoot]
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, hlift]
    push_cast
    tauto
  have e2 : (fun r : ℝ => (r : UnitAddCircle)) ⁻¹' S ∩ Ico 0 1 =
      {r | r ∈ Ico (0 : ℝ) 1 ∧ bad X k G r} := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, hlift]
    tauto
  rw [e1] at hm
  rw [e2] at hb
  exact hm.trans hb.symm


end Pullback528
