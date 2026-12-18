import ArcsFoldPlan
import FoldFourier810
import FoldModulation810

open Complex Real MeasureTheory FourierTransform

namespace FoldGHat810

set_option maxHeartbeats 1000000

lemma cutoff_compact {η : ℝ → ℝ} (hs : ∀ y, (y < 1 ∨ 4 < y) → η y = 0) :
    HasCompactSupport (fun v : ℝ => (Real.exp v * η (Real.exp v) : ℝ)) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc 0 (Real.log 4)) isCompact_Icc isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro v hv
  have hn : η (Real.exp v) ≠ 0 := fun h => hv (by simp [h])
  have hlow : 1 ≤ Real.exp v := le_of_not_gt (fun h => hn (hs _ (Or.inl h)))
  have hhi : Real.exp v ≤ 4 := le_of_not_gt (fun h => hn (hs _ (Or.inr h)))
  constructor
  · simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 1) hlow
  · simpa using Real.log_le_log (Real.exp_pos v) hhi

lemma gh_integrable {G : ℝ → ℂ} (hF : Integrable (𝓕 G)) :
    Integrable (fun u : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))) := by
  exact (hF.comp_div (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul _

lemma gh_L1 {G : ℝ → ℂ} (hF : Integrable (𝓕 G)) :
    (∫ u : ℝ, ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))‖) =
      ∫ u : ℝ, ‖𝓕 G u‖ := by
  simp_rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [integral_const_mul, Measure.integral_comp_div (fun u => ‖𝓕 G u‖) (2 * Real.pi),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  simp only [smul_eq_mul]
  field_simp

theorem ghat : ArcsFold.ArcsMJ.GHat := by
  intro η hη hs
  let a : ℝ → ℂ := fun v => (Real.exp v * η (Real.exp v) : ℝ)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul (hη.comp Real.contDiff_exp))
  have hac : HasCompactSupport a := (cutoff_compact hs).comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  have hai : Integrable a := ha.continuous.integrable_of_hasCompactSupport hac
  obtain ⟨D, hD, hDbound⟩ := FoldModulation810.uniform_second_L1 ha hac
  let A : ℝ := ∫ v, ‖a v‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let Cg : ℝ := 1 + Real.pi * (A + (4 * Real.pi ^ 2)⁻¹ * D)
  have hCg : 0 < Cg := by dsimp [Cg]; positivity
  refine ⟨Cg, hCg, ?_⟩
  intro μ
  dsimp only
  let G : ℝ → ℂ := fun v => a v * FoldModulation810.osc μ v
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := ha.mul (FoldModulation810.osc_smooth μ)
  have hGc : HasCompactSupport G := hac.mul_right
  have hGi : Integrable G := hG.continuous.integrable_of_hasCompactSupport hGc
  have hG2 : ContDiff ℝ 2 G := hG.of_le (by simp)
  obtain ⟨hF, hFbound⟩ := FoldFourier810.integrable_fourier_C2 hG2 hGc
  let gh : ℝ → ℂ := fun u => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))
  have hghi : Integrable gh := gh_integrable hF
  have hGnorm : ∀ v, ‖G v‖ = ‖a v‖ := by
    intro v
    simp only [G, norm_mul, FoldModulation810.osc_norm, mul_one]
  have hGB : (∫ v, ‖G v‖) = A := by simp_rw [hGnorm]; rfl
  have hformula : ∀ v, G v =
      (Real.exp v * η (Real.exp v) : ℝ) *
        Complex.exp (2 * Real.pi * I * ((μ * Real.exp v : ℝ) : ℂ)) := by
    intro v
    dsimp [G, a, FoldModulation810.osc]
    push_cast
    congr 2 <;> ring
  refine ⟨gh, ?_, hghi, ?_, ?_⟩
  · intro u
    have hi : Integrable (fun v : ℝ => G v * Complex.exp (-I * (u : ℂ) * (v : ℂ))) := by
      refine hGi.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall (fun v => ?_))
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    refine ⟨by simpa only [hformula] using hi, ?_⟩
    dsimp [gh]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← FoldFourier810.ghat_eq G u]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with v
    rw [hformula]
    push_cast
    congr 2 <;> ring
  · change (∫ u, ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))‖) ≤ _
    rw [gh_L1 hF]
    have hQ : 1 ≤ (1 + |μ|) ^ 2 := by nlinarith [abs_nonneg μ]
    have hb := hDbound μ
    calc
      _ ≤ Real.pi * ((∫ v, ‖G v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 G v‖) := hFbound
      _ ≤ Cg * (1 + |μ|) ^ 2 := by
        rw [hGB]
        have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ (4 * Real.pi ^ 2)⁻¹ by positivity)
        have hmulA := mul_le_mul_of_nonneg_left hQ hA
        have hpi : 0 < Real.pi := Real.pi_pos
        dsimp [Cg]
        nlinarith
  · intro y hy
    have hcphase : Continuous (fun u : ℝ => (y : ℂ) ^ ((u : ℂ) * I)) := by
      simp_rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne' : (y : ℂ) ≠ 0)]
      fun_prop
    refine ⟨hghi.mul_bdd (c := 1) hcphase.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_)), ?_⟩
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp
    · rw [show (∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)) = G (Real.log y) from
          by simpa only [gh, Complex.ofReal_mul, Complex.ofReal_ofNat] using
            FoldFourier810.ghat_inversion hG.continuous hGi hF hy, hformula, Real.exp_log hy]


end FoldGHat810
