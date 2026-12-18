import RootEdgeBadRegularity487
import RootEdgeModelIntegralFormula487

namespace Integral528
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

/-- Lemma 1.1 (measurability). -/
lemma rootBox_meas : MeasurableSet rootBox :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ico)

/-- Lemma 1.1 (volume). -/
lemma rootBox_vol : volume rootBox = 15 := by
  change (volume.prod (volume.prod volume))
    (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ Set.Ico (0:ℝ) 1) = 15
  rw [Measure.prod_prod, Measure.prod_prod]
  norm_num [Real.volume_Icc, Real.volume_Ico]

/-- Lemma 1.2: measurable real position map, totalized division, no side condition. -/
lemma gEr_meas (ν : ℤ) (A B : ℝ) (z : Vec) :
    Measurable (fun q : ℝ × ℝ × ℝ => gEr ν A B q.1 q.2.1 q.2.2 z) := by
  unfold gEr tau
  fun_prop

/-- Lemma 1.3: every region (every Key, not only keys) is measurable, given n96. -/
lemma region_meas (h96 : BadRegularity) (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (p : Key X) :
    MeasurableSet (region X k ν A B p) := by
  have hbad : MeasurableSet {r : ℝ | bad X k p.2.1 r} := (h96 X k p.2.1).1
  have hg := gEr_meas ν A B p.1
  have h1 : Measurable (fun q : ℝ × ℝ × ℝ => (gEr ν A B q.1 q.2.1 q.2.2 p.1).1) := hg.fst
  have h2 : Measurable (fun q : ℝ × ℝ × ℝ => (gEr ν A B q.1 q.2.1 q.2.2 p.1).2) := hg.snd
  have hW : MeasurableSet {q : ℝ × ℝ × ℝ | InW A B (gEr ν A B q.1 q.2.1 q.2.2 p.1)} := by
    have e : {q : ℝ × ℝ × ℝ | InW A B (gEr ν A B q.1 q.2.1 q.2.2 p.1)} =
        {q | A ≤ (gEr ν A B q.1 q.2.1 q.2.2 p.1).1} ∩
        {q | (gEr ν A B q.1 q.2.1 q.2.2 p.1).1 ≤ 16 * A} ∩
        {q | B ≤ (gEr ν A B q.1 q.2.1 q.2.2 p.1).2} ∩
        {q | (gEr ν A B q.1 q.2.1 q.2.2 p.1).2 ≤ 2 * B} := by
      ext q; simp only [InW, Set.mem_setOf_eq, Set.mem_inter_iff, and_assoc]
    rw [e]
    exact (((measurableSet_le measurable_const h1).inter
      (measurableSet_le h1 measurable_const)).inter
      (measurableSet_le measurable_const h2)).inter (measurableSet_le h2 measurable_const)
  have hR : MeasurableSet {q : ℝ × ℝ × ℝ | badRoot X k ν p.2.1 q.2.2} := by
    have hm : Measurable (fun q : ℝ × ℝ × ℝ => -(ν : ℝ) * q.2.2) := by fun_prop
    exact hm hbad
  have e2 : region X k ν A B p = rootBox ∩ {q | InW A B (gEr ν A B q.1 q.2.1 q.2.2 p.1)} ∩
      {q | badRoot X k ν p.2.1 q.2.2} := by
    ext q; simp only [region, Set.mem_setOf_eq, Set.mem_inter_iff, and_assoc]
  rw [e2]
  exact (rootBox_meas.inter hW).inter hR

lemma region_sub (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (p : Key X) :
    region X k ν A B p ⊆ rootBox := fun _ hq => hq.1

open Classical in
/-- Lemma 1.4: finite measurable indicator calculus on rootBox. -/
lemma fin_ind {ι : Type*} (S : Finset ι) (E : ι → Set (ℝ × ℝ × ℝ)) (a : ι → ℝ) (c : ℝ)
    (hE : ∀ i, MeasurableSet (E i)) (hsub : ∀ i, E i ⊆ rootBox) :
    IntegrableOn (fun q => c * ∑ i ∈ S, a i * (if q ∈ E i then (1:ℝ) else 0)) rootBox ∧
    ∫ q in rootBox, c * ∑ i ∈ S, a i * (if q ∈ E i then (1:ℝ) else 0) =
      c * ∑ i ∈ S, a i * (volume (E i)).toReal := by
  have hfin : volume rootBox ≠ ⊤ := by rw [rootBox_vol]; exact ENNReal.ofNat_ne_top
  have hfun : (fun q => c * ∑ i ∈ S, a i * (if q ∈ E i then (1:ℝ) else 0)) =
      fun q => c * ∑ i ∈ S, (E i).indicator (fun _ => a i) q := by
    funext q; congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : q ∈ E i
    · rw [if_pos h, Set.indicator_of_mem h, mul_one]
    · rw [if_neg h, Set.indicator_of_notMem h, mul_zero]
  have hint : ∀ i ∈ S, Integrable (fun q => (E i).indicator (fun _ => a i) q)
      (volume.restrict rootBox) := by
    intro i _
    have : IntegrableOn (fun _ : ℝ × ℝ × ℝ => a i) rootBox := integrableOn_const hfin
    exact this.integrable.indicator (hE i)
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact (integrable_finset_sum S hint).const_mul c
  · rw [integral_const_mul, integral_finset_sum S hint]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_indicator_const _ (hE i), Measure.real, Measure.restrict_apply (hE i),
      Set.inter_eq_left.mpr (hsub i), smul_eq_mul, mul_comm]

/-- Lemma 1.7: n96 → n106. -/
theorem n106_of_n96 (h96 : BadRegularity) : ModelIntegralFormula := by
  intro X k ν A B T comp rev
  have hE : ∀ p : Key X, MeasurableSet (region X k ν A B p) := region_meas h96 X k ν A B
  obtain ⟨hI, hEq⟩ := fin_ind (keys X ν T) (region X k ν A B)
    (fun p => weight X k comp rev p * density X p) (C (setup X) ^ 2) hE (region_sub X k ν A B)
  exact ⟨hE, hI, hEq⟩

end Integral528
