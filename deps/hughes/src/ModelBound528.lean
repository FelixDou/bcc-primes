import EngineB
import RootEdgeBadPullback487
import RootEdgeListMass487
import RootEdgeModelMajorant487
import RootEdgeModelIntegralFormula487
import RootEdgeModelBound487

namespace ModelBound528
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

/-- Lemma 1.5 piece: densG ≥ 0. -/
lemma densG_nonneg (X : Data) (G : Finset (Site X)) : 0 ≤ densG X G :=
  Finset.prod_nonneg (fun q _ => inv_nonneg.mpr (by positivity))

open Classical in
/-- Lemmas 2.1-2.10: Engine.B, n97, n106, n107, n104 → n108. -/
theorem n108_of_parts (hB : Engine.B) (h97 : BadPullback) (h106 : ModelIntegralFormula)
    (h107 : ModelMajorant) (h104 : ListMass) : ModelBound := by
  intro F hV
  obtain ⟨hν, hc, hκ, _, _, _, hCflat, hcY, _, _, _⟩ := id hV
  -- Lemma 2.2: constants before data
  obtain ⟨Cg, Lg, hEng⟩ := hB.2 F.K0 F.hK0 F.c F.κ F.Cflat F.cY hc hκ hCflat hcY
  -- Lemma 2.3
  refine ⟨max 1 Cg, max 2 (Real.exp (max 1 Lg)), le_max_left _ _, le_max_left _ _, ?_⟩
  intro x hx X hX k A B T hAt hT comp rev
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hx)
  have hlog : max 1 Lg ≤ Real.log x := by
    have h1 : Real.exp (max 1 Lg) ≤ x := le_trans (le_max_right _ _) hx
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log x := le_trans (le_max_left _ _) hlog
  have hLg : Lg ≤ Real.log x := le_trans (le_max_right _ _) hlog
  -- Lemma 2.4
  obtain ⟨hRoot, hxA, hxB⟩ := id hAt
  have hx6 : 0 < x ^ (1/6 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hA : 0 < A := lt_of_lt_of_le hx6 hxA
  have hBp : 0 < B := lt_of_lt_of_le hx6 hxB
  have hBH := hRoot.1
  have hβ0 : 0 ≤ BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)) :=
    (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hCb0 : (0:ℝ) ≤ max 1 Cg := le_trans zero_le_one (le_max_left _ _)
  have hb0 : 0 ≤ max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)) := mul_nonneg hCb0 hβ0
  have hsc : 0 ≤ sumConstant F := by
    unfold sumConstant U
    have h1 : 0 ≤ 2 * max F.T0 0 + 1 := by linarith [le_max_right F.T0 0]
    have h2 := le_max_right F.ψm 0
    positivity
  have hα0 : 0 ≤ sumConstant F * Real.log x ^ (3 * F.A0) :=
    mul_nonneg hsc (Real.rpow_nonneg (by linarith) _)
  -- Lemma 2.1: measurable bad-root sets, from n106's first conjunct only
  let S : Finset (Site X) → Set ℝ := fun G => {r : ℝ | r ∈ Set.Ico 0 1 ∧ badRoot X k F.ν G r}
  have hSm : ∀ G, MeasurableSet (S G) := by
    intro G
    have hreg := (h106 X k F.ν 1 1 1 false false).1 (e1, G, ∅)
    have hj : Measurable (fun r : ℝ => ((1:ℝ), (1:ℝ), r)) := by fun_prop
    have e : (fun r : ℝ => ((1:ℝ), (1:ℝ), r)) ⁻¹' region X k F.ν 1 1 (e1, G, ∅) = S G := by
      ext r
      simp [region, rootBox, InW, gEr, tau, e1, S]
    rw [← e]; exact hj hreg
  -- Lemma 2.5: Engine.B + n97 → real bound
  have hSb : ∀ G ∈ lists X, (volume (S G)).toReal ≤ max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)) := by
    intro G hG
    have hIsG : IsG (setup X) G := (Finset.mem_filter.mp hG).2
    have h1 := hEng (Real.log x) hLg X hX k G hIsG hBH
    have h2 := h97 X k G F.ν hν
    have e : {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ (Test1r X k G r ∧ Test2r X G r)} =
        {r : ℝ | r ∈ Set.Ico 0 1 ∧ bad X k G r} := by
      ext r; simp only [bad, Set.mem_setOf_eq, Set.mem_Ico, and_assoc]
    rw [e, ← h2] at h1
    have h3 : ENNReal.ofReal (Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3:ℝ))) ≤
        ENNReal.ofReal (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3:ℝ))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hβ0)
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans h1 h3)
    rwa [ENNReal.toReal_ofReal hb0] at h4
  -- Lemma 2.6: cylinders
  obtain ⟨H, hHdef⟩ : ∃ H : Finset (Site X) → Set (ℝ × ℝ × ℝ),
      H = fun G => Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ S G := ⟨_, rfl⟩
  have hHm : ∀ G, MeasurableSet (H G) := by
    intro G; rw [hHdef]; exact measurableSet_Icc.prod (measurableSet_Icc.prod (hSm G))
  have hHsub : ∀ G, H G ⊆ rootBox := by
    intro G q hq
    rw [hHdef] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    exact ⟨h1, h2, h3.1⟩
  have hHvol : ∀ G, (volume (H G)).toReal = 15 * (volume (S G)).toReal := by
    intro G
    rw [hHdef]
    change ((volume.prod (volume.prod volume))
      (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ S G)).toReal = _
    rw [Measure.prod_prod, Measure.prod_prod]
    simp only [Real.volume_Icc, ENNReal.toReal_mul]
    norm_num
  -- Lemma 2.7
  obtain ⟨hWint, hWeq⟩ := fin_ind (lists X) H (fun G => densG X G) (C (setup X) ^ 2) hHm hHsub
  -- Lemma 2.8: pointwise comparison on rootBox (n107)
  have hpt : ∀ q ∈ rootBox, 0 ≤ model X k F.ν A B T comp rev q ∧
      model X k F.ν A B T comp rev q ≤ sumConstant F * Real.log x ^ (3 * F.A0) *
        (C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G * (if q ∈ H G then (1:ℝ) else 0)) := by
    intro q hq
    obtain ⟨h0, h1⟩ := h107 F hV x X hX k A B T hAt hL1 hA hBp hT comp rev q hq
    refine ⟨h0, ?_⟩
    have hiff : ∀ G, (q ∈ H G ↔ badRoot X k F.ν G q.2.2) := by
      intro G
      rw [hHdef]
      obtain ⟨h1q, h2q, h3q⟩ := hq
      constructor
      · rintro ⟨_, _, _, hb⟩; exact hb
      · intro hb; exact ⟨h1q, h2q, h3q, hb⟩
    have hs : ∑ G ∈ lists X, densG X G * (if q ∈ H G then (1:ℝ) else 0) =
        ∑ G ∈ lists X, densG X G * (if badRoot X k F.ν G q.2.2 then (1:ℝ) else 0) := by
      refine Finset.sum_congr rfl (fun G _ => ?_)
      by_cases hb : badRoot X k F.ν G q.2.2
      · rw [if_pos ((hiff G).mpr hb), if_pos hb]
      · rw [if_neg (fun h => hb ((hiff G).mp h)), if_neg hb]
    rw [hs]; exact h1
  have hmodInt : IntegrableOn (model X k F.ν A B T comp rev) rootBox :=
    (h106 X k F.ν A B T comp rev).2.1
  have hle : ∫ q in rootBox, model X k F.ν A B T comp rev q ≤
      ∫ q in rootBox, sumConstant F * Real.log x ^ (3 * F.A0) *
        (C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G * (if q ∈ H G then (1:ℝ) else 0)) :=
    setIntegral_mono_on hmodInt (hWint.const_mul _) rootBox_meas (fun q hq => (hpt q hq).2)
  have hnn : 0 ≤ ∫ q in rootBox, model X k F.ν A B T comp rev q :=
    setIntegral_nonneg rootBox_meas (fun q hq => (hpt q hq).1)
  rw [integral_const_mul, hWeq] at hle
  -- Lemma 2.9: n104 middle conjunct
  have hsum : C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G * (volume (H G)).toReal ≤
      15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ))) := by
    calc C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G * (volume (H G)).toReal
        ≤ C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G *
            (15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply Finset.sum_le_sum; intro G hG
          apply mul_le_mul_of_nonneg_left _ (densG_nonneg X G)
          rw [hHvol G]; linarith [hSb G hG]
      _ = (15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)))) *
            (C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)))) * 1 :=
          mul_le_mul_of_nonneg_left (h104 X).2.1 (by positivity)
      _ = 15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ))) := mul_one _
  refine ⟨hnn, ?_⟩
  calc modelIntegral X k F.ν A B T comp rev
      ≤ sumConstant F * Real.log x ^ (3 * F.A0) *
          (C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G * (volume (H G)).toReal) := hle
    _ ≤ sumConstant F * Real.log x ^ (3 * F.A0) *
          (15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum hα0
    _ = 15 * sumConstant F * max 1 Cg * Real.log x ^ (3 * F.A0) *
          f F X hX ^ (-(1 / 3 : ℝ)) := by
        unfold f; ring


end ModelBound528
