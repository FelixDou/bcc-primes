import AuditMain
import AuditCleanCompose

/-!
Outside audit of Main, part 2: thm:moment of the top-level audit's paper for the paper's matrix.

* `eq_main`: (eq:main) (lines 673-678). `M_R` is a nonnegative real and
 `M_R^{1/(2R)} ≤ C_main (L^{ϑ-A_0} + (R(J+1)^{-K})^{1/2} + L^{CK+3A_0+1} f^{-1/20})`, with `C_main` and
 the threshold `L_0` chosen after the fixed data (K, A_0, C, ϑ, the implied constants c_Y, c_ϑ of line 640,
 v_0, η_m, ψ_m, T_0, G_0, G_1) and before the matrix data. The proof is `moment_final` (the four closed
 stages composed, audited before) with its two remaining non-standing hypotheses discharged: `heps` by
 M2 (i) and the bound by M2 (ii); the `0 ≤` by M1.
* `lww_corollary`: the corollary (lines 676-677, 818) at the parameters of [LWW]: `M_R ≤ L^{-2RG}`, by
 `eq_main` at `C = 1/2`, `ϑ = 1/5` with M3 (a) and (b).

The hypotheses left are the paper's standing assumptions of line 640 as `moment_final` states them
(BandHyp, Mertens `v_0 ≤ V_i`, `log f ≤ w_i`, the supports and sup bounds of η and ψ_1, `cmp = cmpM1`) and
the representation `PsiRep ψ_1 g G_0 G_1`, which M4 supplies for every smooth compactly supported ψ_1
(`psiRep_of_smooth` below; `G_0, G_1` are then whatever M4 provides).
-/

open Reg Count Dirty
open scoped ContDiff

namespace AuditMainCompose

/-- `C_l`: the constant of lem:clean. -/
noncomputable def Cl (K : ℕ) (v0 ηm ψm T0 G0 G1 : ℝ) : ℝ := Clean.Cclean K v0 ηm ψm T0 G0 G1

/-- `C_d`: the number of nonempty mask pairs times the prefactor of `Cdirty` at
`Cc = 4 η_m² ψ_m`, `Ct = |T_0|`, `Cx = CxB2`. -/
noncomputable def Cd (K : ℕ) (v0 ηm ψm T0 : ℝ) : ℝ :=
  ((2 ^ K) ^ 2 - 1) *
    (16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ K * Real.sqrt ((K : ℝ) + 1) +
      16 * (2 * |T0| + 1) * (4 * ηm ^ 2 * ψm) + BoxB2.CxB2 K v0 |T0| (4 * ηm ^ 2 * ψm))

lemma Cl_nonneg (K : ℕ) (v0 ηm ψm T0 G0 G1 : ℝ) (hv0 : 0 < v0) (hψm : 0 ≤ ψm) (hG0 : 0 ≤ G0)
    (hG1 : 0 ≤ G1) : 0 ≤ Cl K v0 ηm ψm T0 G0 G1 := by
  unfold Cl Clean.Cclean Clean.Cone Clean.Cb Clean.Cschur Box.boxConstant
  have hv : 0 ≤ v0⁻¹ := inv_nonneg.mpr hv0.le
  have hG : 0 ≤ G0 + G1 := add_nonneg hG0 hG1
  have h1 : 0 ≤ 3 * ηm ^ 2 * v0⁻¹ ^ K := by positivity
  have h2 : 0 ≤ 1000 * (4 * (Clean.Ct T0 + 16) ^ 2 + 1) * (G0 + G1) := by positivity
  have h3 : 0 ≤ 64 * (K : ℝ) * (2 * |T0| + 1) * ηm ^ 2 * ψm * v0⁻¹ := by positivity
  exact add_nonneg (mul_nonneg h1 h2) h3

lemma Cd_nonneg (K : ℕ) (v0 ηm ψm T0 : ℝ) (hψm : 0 ≤ ψm) : 0 ≤ Cd K v0 ηm ψm T0 := by
  unfold Cd BoxB2.CxB2
  have hm : 0 ≤ max 1 v0⁻¹ := le_trans zero_le_one (le_max_left _ _)
  have h2 : (1 : ℝ) ≤ (2 ^ K) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hc : 0 ≤ 4 * ηm ^ 2 * ψm := by positivity
  have h3 : 0 ≤ 16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ K * Real.sqrt ((K : ℝ) + 1) := by positivity
  have h4 : 0 ≤ 16 * (2 * |T0| + 1) * (4 * ηm ^ 2 * ψm) := by positivity
  have h5 : 0 ≤ 64 * (4 * ηm ^ 2 * ψm) * (|T0| + 16) ^ 2 * (max 1 v0⁻¹) ^ K := by positivity
  exact mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (add_nonneg h3 h4) h5)

/-- The base of `moment_final`'s bound is M2's `P` with `Cl`, `Cd` above, `K = X.K`, `J = X.J`, `Y = k.Y`. -/
lemma base_eq (X : Data) (k : Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (R : ℕ) :
    Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹) +
        ((2 ^ X.K) ^ 2 - 1) *
          AuditCompose.Cdirty X k f v0 ηm ψm L A0 (4 * ηm ^ 2 * ψm) |T0|
            (BoxB2.CxB2 X.K v0 |T0| (4 * ηm ^ 2 * ψm)) R =
      Cl X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹) +
        Cd X.K v0 ηm ψm T0 *
          (Real.sqrt (((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
              ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ))) +
            ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + k.Y ^ (-(0.05 : ℝ)))) := by
  unfold Cl Cd AuditCompose.Cdirty
  ring

lemma real_of_nonneg (M : ℂ) (him : M.im = 0) (hre : 0 ≤ M.re) :
    M = ((M.re : ℝ) : ℂ) ∧ ‖M‖ = M.re := by
  have hM : M = ((M.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  refine ⟨hM, ?_⟩
  conv_lhs => rw [hM]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]

/-- **(eq:main)** for the paper's matrix (lines 673-678). -/
theorem eq_main (K : ℕ) (A0 C θ cY cθ v0 ηm ψm T0 G0 G1 : ℝ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hv0 : 0 < v0) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (g : ℝ → ℂ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) →
      (∀ x, T0 < |x| → k.ψ1 x = 0) → Clean.PsiRep k.ψ1 g G0 G1 →
      moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R =
          (((moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re : ℝ) : ℂ) ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  by_cases hpos : 0 ≤ ψm ∧ 0 ≤ G0 ∧ 0 ≤ G1
  · obtain ⟨hψm, hG0, hG1⟩ := hpos
    obtain ⟨Cmain, L0, hM2⟩ := AuditMain.m2.2 K A0 C θ cY cθ (Cl K v0 ηm ψm T0 G0 G1)
      (Cd K v0 ηm ψm T0) hK hA0 hC hθ0 hθ1 hcY hcθ (Cl_nonneg K v0 ηm ψm T0 G0 G1 hv0 hψm hG0 hG1)
      (Cd_nonneg K v0 ηm ψm T0 hψm)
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
    have hmf := AuditCleanCompose.moment_final X k L A0 f v0 ηm ψm T0 G0 G1 g R hcmp hBand hv0 hV
      hf1 hw hη hψ hY hL1 hA0 hηs hψs hrep hB (by rw [hXK]; exact heps)
    rw [base_eq, hXK] at hmf
    have hroot := hmain _ hmf
    obtain ⟨him, hre⟩ := AuditMain.m1 (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R
    obtain ⟨hM, hnorm⟩ := real_of_nonneg _ him hre
    refine ⟨hM, hre, ?_⟩
    rw [← hnorm]
    exact hroot
  · refine ⟨0, 0, ?_⟩
    intro X k L f g R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hψ hηs hψs hrep
    exfalso
    apply hpos
    refine ⟨le_trans (abs_nonneg _) (hψ 0),
      le_trans (MeasureTheory.integral_nonneg fun v => norm_nonneg _) hrep.2.2.1, ?_⟩
    have h1 := hrep.2.2.2 1 one_pos
    rw [div_one] at h1
    exact le_trans (MeasureTheory.integral_nonneg fun v => norm_nonneg _) h1

/-- **The corollary of thm:moment** (lines 676-677, 818) at the parameters of [LWW] (line 640):
`f = exp(L^{1/10})`, `J = ⌊L^{0.01}⌋`, `R = ⌈L^{1/2}/2⌉`, `ϑ = 1/5`: `0 ≤ M_R ≤ L^{-2RG}`. -/
theorem lww_corollary (K : ℕ) (G A0 cY cθ v0 ηm ψm T0 G0 G1 : ℝ)
    (hG : 0 < G) (hA0 : G + 3 < A0) (hK : 200 * (G + 3) < (K : ℝ)) (hcY : 0 < cY) (hcθ : 0 < cθ)
    (hv0 : 0 < v0) :
    ∃ Lstar : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (g : ℝ → ℂ) (R : ℕ),
      X.K = K → Lstar ≤ L → f = Real.exp (L ^ (1 / 10 : ℝ)) → X.J = ⌊L ^ (0.01 : ℝ)⌋₊ →
      R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ →
      1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ (1 / 5 : ℝ) →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) →
      (∀ x, T0 < |x| → k.ψ1 x = 0) → Clean.PsiRep k.ψ1 g G0 G1 →
      (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).im = 0 ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ≤
          L ^ (-(2 * (R : ℝ) * G)) := by
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  obtain ⟨Cmain, L0, hmain⟩ := eq_main K A0 (1 / 2) (1 / 5) cY cθ v0 ηm ψm T0 G0 G1 hK1
    (by linarith) (by norm_num) (by norm_num) (by norm_num) hcY hcθ hv0
  obtain ⟨L1, ha⟩ := AuditMain.m3.2.1 G A0 K hG hA0 hK
  obtain ⟨L2, hb⟩ := AuditMain.m3.2.2.1 G A0 K hG hA0 hK (max Cmain 1)
    (lt_of_lt_of_le one_pos (le_max_right _ _))
  refine ⟨max (max L0 L1) (max L2 1), ?_⟩
  intro X k L f g R hXK hL hf hJ hR hY hfY hlogY hcmp hBand hV hw hη hψ hηs hψs hrep
  have hL0 : L0 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL1 : L1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL2 : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLone : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hLone
  have hfpos : 0 < f := by rw [hf]; exact Real.exp_pos _
  obtain ⟨hR1, hRL, hq, hfL⟩ := ha L hL1 f X.J R hf hJ hR
  obtain ⟨-, hre, hbound⟩ := hmain X k L f g R hXK hL0 hR1 hRL hq hfL hY hfY hlogY hcmp hBand hV hw
    hη hψ hηs hψs hrep
  obtain ⟨him, -⟩ := AuditMain.m1 (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R
  obtain ⟨-, hnorm⟩ := real_of_nonneg _ him hre
  have hbr : 0 ≤ L ^ ((1 / 5 : ℝ) - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
      L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)) := by
    have e1 := Real.rpow_nonneg hLpos.le ((1 / 5 : ℝ) - A0)
    have e2 := Real.sqrt_nonneg ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹)
    have e3 := Real.rpow_nonneg hLpos.le ((1 / 2 : ℝ) * K + 3 * A0 + 1)
    have e4 := Real.rpow_nonneg hfpos.le (-(1 / 20 : ℝ))
    have e5 := mul_nonneg e3 e4
    linarith
  have hfin := hb L hL2 f X.J R hf hJ hR (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R)
    (by rw [hnorm]; exact le_trans hbound (mul_le_mul_of_nonneg_right (le_max_left _ _) hbr))
  rw [hnorm] at hfin
  exact ⟨him, hre, hfin⟩

/-- M4 supplies the representation for every smooth compactly supported real ψ_1 (lines 640, 763). -/
theorem psiRep_of_smooth (ψ : ℝ → ℝ) (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    ∃ (g : ℝ → ℂ) (G0 G1 : ℝ), Clean.PsiRep ψ g G0 G1 :=
  AuditMain.m4.2 ψ hs hc

end AuditMainCompose
