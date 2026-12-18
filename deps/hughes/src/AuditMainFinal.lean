import AuditMainNonVac

/-!
Outside audit of Main, part 4: thm:moment with ψ₁ as the paper fixes it (line 640: a real
`ψ_1 ∈ C_c^∞(ℝ)`), with no Fourier representation, sup bound or support radius assumed for ψ₁: M4 supplies
`g, G_0, G_1`; continuity and compact support supply `ψ_m` and `T_0`.

* `eq_main_smooth`: (eq:main) for the paper's matrix, `C_main` and `L_0` depending only on the fixed data
 (K, A_0, C, ϑ, c_Y, c_ϑ, v_0, η_m and the fixed ψ).
* `lww_corollary_smooth`: `0 ≤ M_R ≤ L^{-2RG}` at the parameters of [LWW].
* `eqMainSmooth_nonvac`, `corollarySmooth_nonvac`: the hypotheses of each hold jointly above every
 threshold, for the C^∞ bump of Clean as ψ.

The only analytic input left as a hypothesis is Mertens' `v_0 ≤ V_i` (line 640), with the other standing
assumptions of line 640 (`BandHyp`, `log f ≤ w_i`, `Y ≫ f`, `log Y ≪ L^ϑ`, the support and bound of η,
`cmp = cmpM1`).
-/

open Reg Count Dirty
open scoped ContDiff

namespace AuditMainFinal

theorem eq_main_smooth (K : ℕ) (A0 C θ cY cθ v0 ηm : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hv0 : 0 < v0) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R =
          (((moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re : ℝ) : ℂ) ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  obtain ⟨g, G0, G1, hrep⟩ := AuditMain.m4.2 ψ hs hc
  obtain ⟨ψm, hψm⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨T0, hT0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hc.isCompact.isBounded
  obtain ⟨Cmain, L0, h⟩ :=
    AuditMainCompose.eq_main K A0 C θ cY cθ v0 ηm ψm T0 G0 G1 hK hA0 hC hθ0 hθ1 hcY hcθ hv0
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

theorem lww_corollary_smooth (K : ℕ) (G A0 cY cθ v0 ηm : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hG : 0 < G) (hA0 : G + 3 < A0) (hK : 200 * (G + 3) < (K : ℝ)) (hcY : 0 < cY) (hcθ : 0 < cθ)
    (hv0 : 0 < v0) :
    ∃ Lstar : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → Lstar ≤ L → f = Real.exp (L ^ (1 / 10 : ℝ)) → X.J = ⌊L ^ (0.01 : ℝ)⌋₊ →
      R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ →
      1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ (1 / 5 : ℝ) →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).im = 0 ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ≤
          L ^ (-(2 * (R : ℝ) * G)) := by
  obtain ⟨g, G0, G1, hrep⟩ := AuditMain.m4.2 ψ hs hc
  obtain ⟨ψm, hψm⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨T0, hT0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hc.isCompact.isBounded
  obtain ⟨Lstar, h⟩ :=
    AuditMainCompose.lww_corollary K G A0 cY cθ v0 ηm ψm T0 G0 G1 hG hA0 hK hcY hcθ hv0
  refine ⟨Lstar, ?_⟩
  intro X k L f R hXK hL hf hJ hR hY hfY hlogY hcmp hBand hV hw hη hηs hψ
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
  exact h X k L f g R hXK hL hf hJ hR hY hfY hlogY hcmp hBand hV hw hη hψb hηs hψs hrep'

lemma psi_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) CompactWitness.psi :=
  contDiff_const.mul CompactWitness.bump_smooth

lemma psi_ne : CompactWitness.psi ≠ fun _ => 0 := by
  intro h
  have := CompactWitness.psi_zero_pos
  rw [h] at this
  exact lt_irrefl 0 this

theorem eqMainSmooth_nonvac (K : ℕ) (A0 C θ cY cθ v0 : ℝ) (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY) (hcθ : 0 < cθ) (hv0' : v0 ≤ 1 / 2) :
    ContDiff ℝ (∞ : WithTop ℕ∞) CompactWitness.psi ∧ HasCompactSupport CompactWitness.psi ∧
    CompactWitness.psi ≠ (fun _ => 0) ∧
    ∃ ηm : ℝ, ∀ L0 : ℝ, ∃ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K ∧ 1 ≤ X.J ∧ L0 ≤ L ∧ 1 ≤ R ∧ (R : ℝ) ≤ L ^ C ∧ (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 ∧
      L ^ (4 * C * K + 1) ≤ f ∧ 1 ≤ k.Y ∧ f ≤ cY * k.Y ∧ Real.log k.Y ≤ cθ * L ^ θ ∧
      k.cmp = cmpM1 L A0 k.Y ∧ BandHyp X ∧ (∀ i, v0 ≤ Vb X i) ∧ (∀ i, Real.log f ≤ X.w i) ∧
      (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = CompactWitness.psi := by
  obtain ⟨ηm, _, _, _, _, h⟩ :=
    AuditMainNonVac.eqMain_nonvac K A0 C θ cY cθ v0 hK hA0 hC hθ0 hθ1 hcY hcθ hv0'
  refine ⟨psi_smooth, CompactWitness.psi_compact, psi_ne, ηm, fun L0 => ?_⟩
  obtain ⟨X, k, L, f, -, R, h1, hJ, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -, h16, -,
    -, h19⟩ := h L0
  exact ⟨X, k, L, f, R, h1, hJ, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h16, h19⟩

theorem corollarySmooth_nonvac (K : ℕ) (A0 cY cθ v0 : ℝ) (hcY : 0 < cY) (hcθ : 0 < cθ)
    (hv0' : v0 ≤ 1 / 2) :
    ContDiff ℝ (∞ : WithTop ℕ∞) CompactWitness.psi ∧ HasCompactSupport CompactWitness.psi ∧
    CompactWitness.psi ≠ (fun _ => 0) ∧
    ∃ ηm : ℝ, ∀ Lstar : ℝ, ∃ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K ∧ 1 ≤ X.J ∧ Lstar ≤ L ∧ f = Real.exp (L ^ (1 / 10 : ℝ)) ∧ X.J = ⌊L ^ (0.01 : ℝ)⌋₊ ∧
      R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ ∧ 1 ≤ k.Y ∧ f ≤ cY * k.Y ∧ Real.log k.Y ≤ cθ * L ^ (1 / 5 : ℝ) ∧
      k.cmp = cmpM1 L A0 k.Y ∧ BandHyp X ∧ (∀ i, v0 ≤ Vb X i) ∧ (∀ i, Real.log f ≤ X.w i) ∧
      (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = CompactWitness.psi := by
  obtain ⟨ηm, _, _, _, _, h⟩ := AuditMainNonVac.corollary_nonvac K A0 cY cθ v0 hcY hcθ hv0'
  refine ⟨psi_smooth, CompactWitness.psi_compact, psi_ne, ηm, fun Lstar => ?_⟩
  obtain ⟨X, k, L, f, -, R, h1, hJ, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, h15, -, -,
    h18⟩ := h Lstar
  exact ⟨X, k, L, f, R, h1, hJ, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h15, h18⟩

end AuditMainFinal
