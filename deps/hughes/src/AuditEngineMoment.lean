import AuditMertensFinal
import AuditEngine

/-!
Outside audit of EngineDet, part 2: thm:moment for the per-list moments of line 1008.

`AuditMertensFinal.eq_main_bands` bounds `M_R = ⟨u, (A A^*)^R u⟩`. The engine (line 1008) needs the same
bound for `∑_G M_R^{(G)}`, the sum over lists of the per-list moments, which is not `M_R`. Here the chain of
compositions that led to `eq_main_bands` is repeated with Core's `Reg.Root` replaced by
EngineDet's `EngineG.G` (c). Every other step is the closed proof used before.

* `sumG X k R` : `∑_{G list} Re M_R^{(G)}` for the paper's matrix.
* `sumG_nonneg`, `momentG_real` : from `EngineG.G` (b).
* `moment_boundG`, `moment_bound_clean_onlyG`, `moment_finalG` : the three starting inequalities.
* `eq_mainG`, `eq_main_smoothG`, `eq_main_bandsG` : (eq:main) for `sumG`, with the hypotheses of
 `eq_main`, `eq_main_smooth` and `eq_main_bands` respectively, and the same quantifier order.
-/

open Reg Count Dirty Engine
open scoped ContDiff

namespace AuditEngineMoment

/-- `∑_{G list} Re M_R^{(G)}` for the paper's matrix (line 1008). -/
noncomputable def sumG (X : Data) (k : Kern) (R : ℕ) : ℝ :=
  ∑ G ∈ Finset.univ.filter (IsG (setup X)),
    (momentG (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R G).re

/-- The hypotheses of `EngineG.G` hold for the paper's matrix, so (a), (b), (c) hold for every family of
bounds. -/
theorem g_paper (X : Data) (k : Kern) (R : ℕ)
    (c : Finset (Fin (setup X).K) → Finset (Fin (setup X).K) → ℝ)
    (hc : ∀ St I, IsBound (MB (setup X) (AuditCompose.AAA X k) St I (X.K * R)) (c St I)) :
    (∀ G : Finset (setup X).S, (momentG (setup X) (AuditCompose.AAA X k) R G).im = 0 ∧
        0 ≤ (momentG (setup X) (AuditCompose.AAA X k) R G).re) ∧
      sumG X k R ≤ (∑ St, ∑ I, c St I) ^ (2 * R) := by
  obtain ⟨-, hb, hcc⟩ := (AuditEngine.g (setup X)).2 (AuditCompose.AAA X k)
    (AuditCompose.linesAgree X k) (AuditCompose.joinedSupport X k) (AuditCompose.vNonneg X)
    (AuditCompose.nuSum X) R c hc
  exact ⟨hb, hcc⟩

theorem moment_boundG (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct Cx cClean : ℝ) (R : ℕ)
    (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 0 < L) (hCt : 0 ≤ Ct) (hCx : 0 ≤ Cx)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y)
    (hct : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1)
    (hcompF : ∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) (X.K * R),
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I (X.K * R)) t ≤
        Cx * ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))))
    (hcompBk : ∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ s : QuadB (setup X) (X.K * R),
      rowW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I (X.K * R)) s ≤
        Cx * ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))))
    (hclean : IsBound (MB (setup X) (AuditCompose.AAA X k) ∅ ∅ (X.K * R)) cClean) :
    0 ≤ sumG X k R ∧ sumG X k R ≤
      (cClean + ((2 ^ X.K) ^ 2 - 1) * AuditCompose.Cdirty X k f v0 ηm ψm L A0 Cc Ct Cx R) ^ (2 * R) := by
  have hdirty := AuditDirty.dirtyNorm X k f v0 ηm ψm L A0 Cc Ct Cx (Good X k) hBand hv0 hV hf hw hη hψ
    (fun s hs => hs.2) hY hL hCt hCx hcc hct (X.K * R) hB heps hcompF hcompBk
  have hg := g_paper X k R
    (fun St I => if St = ∅ ∧ I = ∅ then cClean
      else AuditCompose.Cdirty X k f v0 ηm ψm L A0 Cc Ct Cx R)
    (by
      intro St I
      split_ifs with h
      · rw [h.1, h.2]
        exact hclean
      · exact hdirty St I h)
  have hroot := hg.2
  rw [AuditCompose.sum_masks] at hroot
  exact ⟨Finset.sum_nonneg (fun G _ => (hg.1 G).2), hroot⟩

theorem moment_bound_clean_onlyG (X : Data) (k : Kern) (f v0 ηm ψm L A0 Cc Ct cClean : ℝ) (R : ℕ)
    (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 0 < L) (hCt : 0 ≤ Ct)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y)
    (hct : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1)
    (hclean : IsBound (MB (setup X) (AuditCompose.AAA X k) ∅ ∅ (X.K * R)) cClean) :
    0 ≤ sumG X k R ∧ sumG X k R ≤
      (cClean + ((2 ^ X.K) ^ 2 - 1) *
        AuditCompose.Cdirty X k f v0 ηm ψm L A0 Cc Ct (BoxB2.CxB2 X.K v0 Ct Cc) R) ^ (2 * R) :=
  moment_boundG X k f v0 ηm ψm L A0 Cc Ct (BoxB2.CxB2 X.K v0 Ct Cc) cClean R
    hBand hv0 hV hf hw hη hψ hY hL hCt
    (AuditBoxCompose.cx_nonneg X.K v0 Ct Cc hCt (AuditBoxCompose.cc_nonneg k L A0 Cc hY hL hcc))
    hcc hct hB heps
    (fun St I hI t => AuditBox.b2Col X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct (X.K * R) St I hI t)
    (fun St I hSt s => AuditBox.b2Row X k f v0 L A0 Cc Ct (Good X k) hBand hv0 hV hf hw
      (fun s hs => hs.1) hY hCt hcc hct (X.K * R) St I hSt s)
    hclean

theorem moment_finalG (X : Data) (k : Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ) (R : ℕ)
    (hcmp : k.cmp = cmpM1 L A0 k.Y) (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i)
    (hf : 1 ≤ f) (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 1 ≤ L) (hA0 : 0 < A0) (hηs : ∀ x, (x < 1 ∨ 4 < x) → k.η x = 0)
    (hψs : ∀ x, T0 < |x| → k.ψ1 x = 0) (hrep : Clean.PsiRep k.ψ1 g G0 G1)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1) :
    0 ≤ sumG X k R ∧ sumG X k R ≤
      (Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹) +
        ((2 ^ X.K) ^ 2 - 1) *
          AuditCompose.Cdirty X k f v0 ηm ψm L A0 (4 * ηm ^ 2 * ψm) |T0|
            (BoxB2.CxB2 X.K v0 |T0| (4 * ηm ^ 2 * ψm)) R) ^ (2 * R) :=
  moment_bound_clean_onlyG X k f v0 ηm ψm L A0 (4 * ηm ^ 2 * ψm) |T0| _ R
    hBand hv0 hV hf hw hη hψ hY (lt_of_lt_of_le zero_lt_one hL) (abs_nonneg _)
    (AuditCleanCompose.psiComp_bound k L A0 ηm ψm hcmp hη hψ hY hL hA0)
    (AuditCleanCompose.psiComp_support k T0 hY hψs) hB heps
    (AuditCleanCompose.clean_closed X k L A0 f v0 ηm ψm T0 G0 G1 g hcmp hBand hv0 hV hf hw hη hψ hY hL
      hA0 hηs hψs hrep (X.K * R))

/-- **(eq:main) for `∑_G M_R^{(G)}`**, with the hypotheses and quantifier order of
`AuditMainCompose.eq_main`. -/
theorem eq_mainG (K : ℕ) (A0 C θ cY cθ v0 ηm ψm T0 G0 G1 : ℝ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hv0 : 0 < v0) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (g : ℝ → ℂ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) →
      (∀ x, T0 < |x| → k.ψ1 x = 0) → Clean.PsiRep k.ψ1 g G0 G1 →
      0 ≤ sumG X k R ∧
        sumG X k R ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  by_cases hpos : 0 ≤ ψm ∧ 0 ≤ G0 ∧ 0 ≤ G1
  · obtain ⟨hψm, hG0, hG1⟩ := hpos
    obtain ⟨Cmain, L0, hM2⟩ := AuditMain.m2.2 K A0 C θ cY cθ (AuditMainCompose.Cl K v0 ηm ψm T0 G0 G1)
      (AuditMainCompose.Cd K v0 ηm ψm T0) hK hA0 hC hθ0 hθ1 hcY hcθ
      (AuditMainCompose.Cl_nonneg K v0 ηm ψm T0 G0 G1 hv0 hψm hG0 hG1)
      (AuditMainCompose.Cd_nonneg K v0 ηm ψm T0 hψm)
    refine ⟨Cmain, max L0 1, ?_⟩
    intro X k L f g R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hψ hηs hψs hrep
    have hL0 : L0 ≤ L := le_trans (le_max_left _ _) hL
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hexp : (0 : ℝ) ≤ 4 * C * K + 1 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)) zero_le_one
    have hf1 : 1 ≤ f := le_trans (Real.one_le_rpow hL1 hexp) hfL
    obtain ⟨heps, hmain⟩ := hM2 L f k.Y X.J R hL0 hR hRL hq hfL hY hfY hlogY
    have hB : 1 ≤ X.K * R := by
      rw [hXK]
      exact Nat.mul_pos (by omega) (by omega)
    have hmf := moment_finalG X k L A0 f v0 ηm ψm T0 G0 G1 g R hcmp hBand hv0 hV
      hf1 hw hη hψ hY hL1 hA0 hηs hψs hrep hB (by rw [hXK]; exact heps)
    obtain ⟨hnn, hmf⟩ := hmf
    rw [AuditMainCompose.base_eq, hXK] at hmf
    have hnorm : ‖((sumG X k R : ℝ) : ℂ)‖ = sumG X k R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    have hroot := hmain ((sumG X k R : ℝ) : ℂ) (by rw [hnorm]; exact hmf)
    rw [hnorm] at hroot
    exact ⟨hnn, hroot⟩
  · refine ⟨0, 0, ?_⟩
    intro X k L f g R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hψ hηs hψs hrep
    exfalso
    apply hpos
    refine ⟨le_trans (abs_nonneg _) (hψ 0),
      le_trans (MeasureTheory.integral_nonneg fun v => norm_nonneg _) hrep.2.2.1, ?_⟩
    have h1 := hrep.2.2.2 1 one_pos
    rw [div_one] at h1
    exact le_trans (MeasureTheory.integral_nonneg fun v => norm_nonneg _) h1

/-- (eq:main) for `∑_G M_R^{(G)}` with ψ₁ a fixed smooth compactly supported function, as
`AuditMainFinal.eq_main_smooth`. -/
theorem eq_main_smoothG (K : ℕ) (A0 C θ cY cθ v0 ηm : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hv0 : 0 < v0) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      0 ≤ sumG X k R ∧
        sumG X k R ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  obtain ⟨g, G0, G1, hrep⟩ := AuditMain.m4.2 ψ hs hc
  obtain ⟨ψm, hψm⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨T0, hT0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hc.isCompact.isBounded
  obtain ⟨Cmain, L0, h⟩ := eq_mainG K A0 C θ cY cθ v0 ηm ψm T0 G0 G1 hK hA0 hC hθ0 hθ1 hcY hcθ hv0
  refine ⟨Cmain, L0, ?_⟩
  intro X k L f R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hηs hψ
  have hψb : ∀ x, |k.ψ1 x| ≤ ψm := fun x => by rw [hψ, ← Real.norm_eq_abs]; exact hψm x
  have hψs : ∀ x, T0 < |x| → k.ψ1 x = 0 := by
    intro x hx
    rw [hψ]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := hT0 hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    linarith
  have hrep' : Clean.PsiRep k.ψ1 g G0 G1 := by rw [hψ]; exact hrep
  exact h X k L f g R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hψb hηs hψs hrep'

/-- **(eq:main) for `∑_G M_R^{(G)}` on the paper's bands at a fixed `c ≥ 2`**, Mertens proved: the
hypotheses and quantifier order of `AuditMertensFinal.eq_main_bands`. This is what line 1008 takes from
thm:moment. -/
theorem eq_main_bandsG (K : ℕ) (A0 C θ cY cθ ηm c : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hc2 : 2 ≤ c) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y →
      (∀ i, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      (∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      0 ≤ sumG X k R ∧
        sumG X k R ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  obtain ⟨v0, W0, hv0, hW0⟩ := AuditMertensFinal.v1.2.2 c hc2
  obtain ⟨Cmain, L0', h⟩ := eq_main_smoothG K A0 C θ cY cθ v0 ηm ψ hs hc hK hA0 hC hθ0 hθ1 hcY hcθ hv0
  refine ⟨Cmain, max L0' (max 1 (Real.exp W0)), ?_⟩
  intro X k L f R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hband hsucc hw hη hηs hψ
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLW : Real.exp W0 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have h1e : (1 : ℝ) ≤ 4 * C * K + 1 := by
    have : (0 : ℝ) ≤ 4 * C * K := mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)
    linarith
  have hLf : L ≤ f := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 h1e
    rw [Real.rpow_one] at this
    exact le_trans this hfL
  have hW0f : W0 ≤ Real.log f := by
    have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
    have h1 : W0 ≤ Real.log L := by
      have := Real.log_le_log (Real.exp_pos W0) hLW
      rwa [Real.log_exp] at this
    exact le_trans h1 (Real.log_le_log hL0 hLf)
  have hw0 : ∀ i, 0 ≤ X.w i := fun i =>
    le_trans (Real.log_nonneg (le_trans hL1 hLf)) (hw i)
  have hsep : ∀ i j, i < j → c * X.w i ≤ X.w j := fun i j hij =>
    (AuditMertensFinal.sep_of_succ X c (by linarith) hw0 hsucc i j hij).le
  have hBand : BandHyp X :=
    ⟨fun i p hp => ⟨((AuditMertensFinal.mem_of_eq X i c (hband i) p).1 hp).1,
        ((AuditMertensFinal.mem_of_eq X i c (hband i) p).1 hp).2.1⟩,
      AuditMertensFinal.disjoint_of_sep X c hband hsep⟩
  have hV : ∀ i, v0 ≤ Vb X i := by
    intro i
    rw [AuditMertensFinal.vb_eq X i c (hband i)]
    exact hW0 _ (le_trans hW0f (hw i))
  exact h X k L f R hXK (le_trans (le_max_left _ _) hL) hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw
    hη hηs hψ

end AuditEngineMoment
