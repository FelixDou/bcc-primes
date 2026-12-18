import C1Core332
import C1Pins332

/-!
# C1 proof: assembly of `CleanC1.C1`

`W = ∫ g(v) M_{θ+v/Y} dv` entrywise (the representation of `psi`), split at `|v| = L^A0/2`:
the core `|v| ≤ L^A0/2` uses `core_bound` (Dirichlet + Outside + NormBound + tensor) with mass
`≤ G0`; the tail `|v| > L^A0/2` uses the Frobenius bound `9 Cb Y` with mass `≤ 2 G1 / L^A0`.
-/

namespace C1P332

open MeasureTheory Matrix Reg CleanC1

theorem W_eq_integral {Y theta A1 A2 : ℝ} {psi : ℝ → ℝ} {g : ℝ → ℂ}
    (hrep : ∀ s : ℝ, (psi s : ℂ) = ∫ v : ℝ, g v * BoxB3.e (v * s)) :
    W Y theta A1 A2 psi = fun k l => ∫ v, g v * Mxi (theta + v / Y) A1 A2 k l := by
  funext k l
  simp only [W, kernel, Mxi]
  rw [hrep, ← integral_mul_const]
  congr 1
  funext v
  rw [mul_assoc, e_add]
  congr 2
  ring

theorem main (hNB : BoxB3.NormBound) (Cb G0 G1 : ℝ) (Y L A0 A1 A2 theta : ℝ) (psi : ℝ → ℝ)
    (g : ℝ → ℂ) (h : Hyp Cb G0 G1 Y L A0 A1 A2 theta psi g) :
    IsBound (W Y theta A1 A2 psi) (C1const Cb G0 G1 * Y * decay Y L A0) := by
  obtain ⟨hY, hL, hA0, hA1, hA2, hA12, hA1c, hA2c, hout, hgi, hrep, hG0, hG1⟩ := h
  have hYpos : 0 < Y := by linarith
  have hdecay := decay_eq (Y := Y) (A0 := A0) hL
  have hY4 : 4 * L ^ A0 < Y := four_lt hL hA0 hY hout
  have ht1 : 1 ≤ L ^ A0 := Real.one_le_rpow hL hA0.le
  set t := L ^ A0 with ht_def
  have htpos : 0 < t := by linarith
  have hCb : 0 < Cb := by nlinarith [mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hA2)]
  have hH1 : 1 ≤ Real.log (2 * Y) := log_ge_one (by linarith)
  have hu0 : 0 ≤ Y ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hYpos.le _
  have hdec0 : 0 ≤ decay Y L A0 := by
    rw [hdecay]
    have h1 : 0 ≤ t⁻¹ * Real.log (2 * Y) := mul_nonneg (inv_nonneg.2 htpos.le) (by linarith)
    have h2 : 0 ≤ Y ^ (-(1 / 10 : ℝ)) * Real.log (2 * Y) := mul_nonneg hu0 (by linarith)
    linarith
  -- the integrand family
  set M : ℝ → Matrix (R A1 A2) (R A1 A2) ℂ := fun v => Mxi (theta + v / Y) A1 A2 with hM_def
  have hMc : ∀ k l, Continuous (fun v => M v k l) := by
    intro k l
    simp only [hM_def, Mxi, BoxB3.e]
    fun_prop
  have hM1 : ∀ v k l, ‖M v k l‖ ≤ 1 := fun v k l => (norm_e _).le
  have hint : ∀ k l, Integrable (fun v => g v * M v k l) volume := fun k l =>
    hgi.mul_bdd (hMc k l).aestronglyMeasurable (Filter.Eventually.of_forall (fun v => hM1 v k l))
  -- the tail set
  set S : Set ℝ := {v : ℝ | t / 2 < |v|} with hS_def
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_abs
  have hW : W Y theta A1 A2 psi =
      (fun k l => ∫ v in Sᶜ, g v * M v k l) + (fun k l => ∫ v in S, g v * M v k l) := by
    rw [W_eq_integral hrep]
    funext k l
    show _ = (∫ v in Sᶜ, g v * M v k l) + (∫ v in S, g v * M v k l)
    rw [add_comm]
    exact (integral_add_compl hSm (hint k l)).symm
  have hβ : 0 ≤ 160 * (Cb + 1) * (Y * decay Y L A0) :=
    mul_nonneg (by linarith) (mul_nonneg hYpos.le hdec0)
  have hcore : IsBound (fun k l => ∫ v in Sᶜ, g v * M v k l)
      ((160 * (Cb + 1) * (Y * decay Y L A0)) * ∫ v in Sᶜ, ‖g v‖) := by
    apply isBound_integral g hgi.integrableOn M (fun k l => (hMc k l).aestronglyMeasurable) hM1 hβ
    rw [ae_restrict_iff' hSm.compl]
    refine Filter.Eventually.of_forall (fun v hv => ?_)
    have hv' : |v| ≤ t / 2 := by
      simp only [hS_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hv
      exact hv
    apply core_bound hNB hY hL hA0 hA1 hA2 hA12 hA1c hA2c hout
    have e1 : |theta + v / Y - theta| = |v| / Y := by
      rw [show theta + v / Y - theta = v / Y by ring, abs_div, abs_of_pos hYpos]
    rw [e1, show t / (2 * Y) = (t / 2) / Y by rw [div_div]]
    exact div_le_div_of_nonneg_right hv' hYpos.le
  have htail : IsBound (fun k l => ∫ v in S, g v * M v k l) ((9 * Cb * Y) * ∫ v in S, ‖g v‖) := by
    apply isBound_integral g hgi.integrableOn M (fun k l => (hMc k l).aestronglyMeasurable) hM1
      (by positivity)
    exact Filter.Eventually.of_forall (fun v => tail_bound _ hA1 hA2 hA12)
  rw [hW]
  refine Cln.isBound_mono (isBound_add hcore htail) ?_
  -- the scalar estimate
  have hI1 : ∫ v in Sᶜ, ‖g v‖ ≤ G0 :=
    (setIntegral_le_integral hgi.norm (Filter.Eventually.of_forall (fun v => norm_nonneg _))).trans hG0
  have hI2 : ∫ v in S, ‖g v‖ ≤ G1 / (t / 2) := hG1 (t / 2) (by linarith)
  have hG1nn : 0 ≤ G1 := by
    have h1 := hG1 1 one_pos
    have h2 : 0 ≤ ∫ v in {v : ℝ | 1 < |v|}, ‖g v‖ := integral_nonneg (fun v => norm_nonneg _)
    rw [div_one] at h1
    linarith
  have hB : 0 ≤ 9 * Cb * Y := by positivity
  have e1 := mul_le_mul_of_nonneg_left hI1 hβ
  have e2 := mul_le_mul_of_nonneg_left hI2 hB
  have hYdec : Y / t ≤ Y * decay Y L A0 := by
    rw [hdecay]
    have h1 : 0 ≤ Y * t⁻¹ * (Real.log (2 * Y) - 1) :=
      mul_nonneg (mul_nonneg hYpos.le (inv_nonneg.2 htpos.le)) (by linarith)
    have h2 : 0 ≤ Y * (Y ^ (-(1 / 10 : ℝ)) * Real.log (2 * Y)) :=
      mul_nonneg hYpos.le (mul_nonneg hu0 (by linarith))
    have h3 : Y * (t⁻¹ * Real.log (2 * Y) + Y ^ (-(1 / 10 : ℝ)) * Real.log (2 * Y)) - Y / t =
        Y * t⁻¹ * (Real.log (2 * Y) - 1) + Y * (Y ^ (-(1 / 10 : ℝ)) * Real.log (2 * Y)) := by
      ring
    linarith
  have e3 : 9 * Cb * Y * (G1 / (t / 2)) = 18 * (Cb * G1) * (Y / t) := by
    field_simp
    ring
  have e4 : 18 * (Cb * G1) * (Y / t) ≤ 18 * (Cb * G1) * (Y * decay Y L A0) :=
    mul_le_mul_of_nonneg_left hYdec (by positivity)
  have key : C1const Cb G0 G1 * Y * decay Y L A0 =
      160 * (Cb + 1) * (Y * decay Y L A0) * G0 + 18 * (Cb * G1) * (Y * decay Y L A0) := by
    unfold C1const
    ring
  rw [key]
  linarith [e1, e2, e3, e4]

/-- `CleanC1.C1`, the frozen statement of n10. -/
theorem c1 : CleanC1.C1 := C1_of_main main

end C1P332
