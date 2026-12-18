import FoldHelpers811
-- unit: MainCore795.lean (sha256 01b2bd9ac65a33b5...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcInt795); proofs unchanged apart from names.

/-!
unit. Core of `ArcsFold.ArcsMJ.ArcIntMain` (the paper line 1066): the abstract rectangle bound `main_core`.
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory

theorem main_core (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) (Hs : ℝ)
    (ph : ℝ → ℂ) (hph : Continuous ph) (hph1 : ∀ s, ‖ph s‖ = 1)
    (CF R T T' a b : ℝ) (hCF : 0 ≤ CF) (hR : 0 ≤ R) (hT : 0 ≤ T) (hTT : T ≤ T')
    (hRT : R + T ≤ T') (hFb : ∀ v s, ‖F v s‖ ≤ CF)
    (ha : (∫ t in (-T')..T', ‖f t‖ ^ 2) ≤ a) (hb : (∫ t in (-T')..T', ‖g t‖ ^ 2) ≤ b)
    (ha0 : 0 < a) (hb0 : 0 < b) :
    Integrable (fun p : ℝ × ℝ =>
      if |p.1| ≤ R ∧ |p.2| ≤ T then F (p.2 / Hs) p.1 * f p.2 * g (p.1 - p.2) * ph p.1 else 0) ∧
    ‖∫ s : ℝ, ∫ t : ℝ,
      if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0‖ ≤
      2 * R * CF * Real.sqrt (a * b) := by
  set Φ : ℝ × ℝ → ℂ := fun p => F (p.2 / Hs) p.1 * f p.2 * g (p.1 - p.2) * ph p.1 with hΦdef
  have hΦ : Continuous Φ := by
    have h1 : Continuous (fun p : ℝ × ℝ => F (p.2 / Hs) p.1) :=
      hF.comp ((continuous_snd.div_const Hs).prodMk continuous_fst)
    exact ((h1.mul (hf.comp continuous_snd)).mul
      (hg.comp (continuous_fst.sub continuous_snd))).mul (hph.comp continuous_fst)
  constructor
  · have hGeq : (fun p : ℝ × ℝ =>
        if |p.1| ≤ R ∧ |p.2| ≤ T then F (p.2 / Hs) p.1 * f p.2 * g (p.1 - p.2) * ph p.1 else 0) =
        Set.indicator (Set.Icc (-R) R ×ˢ Set.Icc (-T) T) Φ := by
      funext p
      simp only [Set.indicator, Set.mem_prod, Set.mem_Icc, abs_le, hΦdef]
    rw [hGeq]
    exact (hΦ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  · set lam : ℝ := Real.sqrt b / Real.sqrt a with hlam
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
    have hl : 0 < lam := div_pos hsb hsa
    -- inner bound
    have inner : ∀ s : ℝ, ‖∫ t : ℝ,
        (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ ≤
        if |s| ≤ R then CF * Real.sqrt (a * b) else 0 := by
      intro s
      by_cases hsR : |s| ≤ R
      · rw [if_pos hsR]
        have hpt : ∀ t : ℝ, ‖(if |s| ≤ R ∧ |t| ≤ T then
            F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ ≤
            (if |t| ≤ T then CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) else 0) := by
          intro t
          by_cases htT : |t| ≤ T
          · rw [if_pos ⟨hsR, htT⟩, if_pos htT, norm_mul, norm_mul, norm_mul, hph1, mul_one]
            have h1 := hFb (t / Hs) s
            have h2 := amgm lam ‖f t‖ ‖g (s - t)‖ hl
            have h3 : 0 ≤ ‖f t‖ * ‖g (s - t)‖ := by positivity
            calc ‖F (t / Hs) s‖ * ‖f t‖ * ‖g (s - t)‖ = ‖F (t / Hs) s‖ * (‖f t‖ * ‖g (s - t)‖) := by
                  ring
              _ ≤ CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) :=
                  mul_le_mul h1 h2 h3 hCF
          · have hn : ¬ (|s| ≤ R ∧ |t| ≤ T) := fun h => htT h.2
            rw [if_neg hn, if_neg htT, norm_zero]
        have hcont : Continuous (fun t : ℝ =>
            CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2)) := by fun_prop
        calc ‖∫ t : ℝ, (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖
            ≤ ∫ t : ℝ, ‖(if |s| ≤ R ∧ |t| ≤ T then
                F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (if |t| ≤ T then
                CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) else 0) := by
              apply integral_mono_of_nonneg
              · exact Filter.Eventually.of_forall (fun t => norm_nonneg _)
              · exact integrable_ite_abs _ hcont T
              · exact Filter.Eventually.of_forall hpt
          _ = ∫ t in (-T)..T, CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) :=
              integral_ite_abs _ hcont T hT
          _ = CF / 2 * (lam * (∫ t in (-T)..T, ‖f t‖ ^ 2) +
                lam⁻¹ * ∫ t in (-T)..T, ‖g (s - t)‖ ^ 2) := by
              have i1 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) MeasureTheory.volume (-T) T :=
                (by fun_prop : Continuous (fun t => ‖f t‖ ^ 2)).intervalIntegrable _ _
              have i2 : IntervalIntegrable (fun t => ‖g (s - t)‖ ^ 2) MeasureTheory.volume (-T) T :=
                (by fun_prop : Continuous (fun t => ‖g (s - t)‖ ^ 2)).intervalIntegrable _ _
              rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
                ← intervalIntegral.integral_add (i1.const_mul lam) (i2.const_mul lam⁻¹),
                ← intervalIntegral.integral_const_mul]
              congr 1
              funext t
              ring
          _ ≤ CF / 2 * (lam * a + lam⁻¹ * b) := by
              have e1 := le_trans (mono_bound f hf T T' hT hTT) ha
              have e2 := le_trans (shift_bound g hg s T T' hT (by linarith)) hb
              have : lam * (∫ t in (-T)..T, ‖f t‖ ^ 2) + lam⁻¹ * ∫ t in (-T)..T, ‖g (s - t)‖ ^ 2 ≤
                  lam * a + lam⁻¹ * b := by
                have hli : 0 < lam⁻¹ := inv_pos.2 hl
                nlinarith
              exact mul_le_mul_of_nonneg_left this (by positivity)
          _ = CF * Real.sqrt (a * b) := by
              rw [hlam, Real.sqrt_mul ha0.le]
              have ea : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha0.le).symm
              have eb : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb0.le).symm
              field_simp
              nth_rewrite 1 [ea]
              nth_rewrite 2 [eb]
              ring
      · rw [if_neg hsR]
        have hz : (fun t : ℝ => (if |s| ≤ R ∧ |t| ≤ T then
            F (t / Hs) s * f t * g (s - t) * ph s else 0)) = fun _ => 0 := by
          funext t
          rw [if_neg (fun h => hsR h.1)]
        rw [hz, integral_zero, norm_zero]
    -- outer bound
    have hc0 : 0 ≤ CF * Real.sqrt (a * b) := by positivity
    calc ‖∫ s : ℝ, ∫ t : ℝ,
          (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖
        ≤ ∫ s : ℝ, ‖∫ t : ℝ,
          (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, (if |s| ≤ R then CF * Real.sqrt (a * b) else 0) := by
          apply integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall (fun s => norm_nonneg _)
          · exact integrable_ite_abs _ continuous_const R
          · exact Filter.Eventually.of_forall inner
      _ = ∫ s in (-R)..R, CF * Real.sqrt (a * b) := integral_ite_abs _ continuous_const R hR
      _ = 2 * R * CF * Real.sqrt (a * b) := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          ring

end ArcIntFold811
