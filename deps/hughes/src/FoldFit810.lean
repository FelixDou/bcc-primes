import ArcsFoldPlan

/-!
Local proof of the exact n38 fit assembly, the paper lines 1049--1051 and 1066.
The top-level audit statement is imported unchanged. No proof of KerInv is assumed except
as the visible argument required by FitAssembly.
-/

namespace FoldFit810

open Complex MeasureTheory

/-- The threshold works for every real X0 and even for Bd = 0. -/
theorem scale_threshold (X0 Bd x M N : ℝ) (hBd : 0 ≤ Bd)
    (hx : max (Real.exp 1) ((max X0 1) ^ (3 : ℕ)) ≤ x)
    (hM : x ^ (1 / 6 : ℝ) ≤ M) (hN : x ^ (1 / 6 : ℝ) ≤ N) :
    1 ≤ Real.log x ^ Bd ∧ 0 < M * N ∧ X0 ≤ M * N := by
  have hex : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hex
  have hlog : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hex
    simpa only [Real.log_exp] using this
  have hT : 0 ≤ max X0 1 := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  have hcube : max X0 1 ≤ x ^ (1 / 3 : ℝ) := by
    calc
      max X0 1 = ((max X0 1) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
        simpa only [one_div, Nat.cast_ofNat] using
          (Real.pow_rpow_inv_natCast hT (by norm_num : (3 : ℕ) ≠ 0)).symm
      _ ≤ x ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hT _) ((le_max_right _ _).trans hx) (by norm_num)
  have hroot : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hprod : x ^ (1 / 3 : ℝ) ≤ M * N := by
    calc
      x ^ (1 / 3 : ℝ) = x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        norm_num
      _ ≤ M * N := mul_le_mul hM hN hroot.le (hroot.le.trans hM)
  exact ⟨Real.one_le_rpow hlog hBd,
    mul_pos (hroot.trans_le hM) (hroot.trans_le hN),
    (le_max_left _ _).trans (hcube.trans hprod)⟩

/-- Pure imaginary powers of positive real bases have modulus exactly one. -/
theorem norm_phase (w t : ℝ) (hw : 0 < w) :
    ‖(w : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hw]
  simp

theorem continuous_phase (w : ℝ) (hw : 0 < w) :
    Continuous (fun t : ℝ => (w : ℂ) ^ ((t : ℂ) * I)) := by
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  simp_rw [Complex.cpow_def_of_ne_zero hwc]
  fun_prop

/-- This needs only the product L1 conclusion of KerInv, with no decay-order restriction. -/
theorem integrable_phases (F : ℝ → ℝ → ℂ) (X w w' : ℝ)
    (hF : Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1))
    (hw : 0 < w) (hw' : 0 < w') :
    Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1 *
      (w : ℂ) ^ ((p.2 : ℂ) * I) *
      (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) := by
  have h1 : Continuous (fun p : ℝ × ℝ => (w : ℂ) ^ ((p.2 : ℂ) * I)) :=
    (continuous_phase w hw).comp continuous_snd
  have h2 : Continuous (fun p : ℝ × ℝ =>
      (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) :=
    (continuous_phase w' hw').comp (continuous_fst.sub continuous_snd)
  have hi := hF.mul_bdd h1.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => (norm_phase w p.2 hw).le))
  exact hi.mul_bdd h2.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => (norm_phase w' (p.1 - p.2) hw').le))

theorem fitAssembly : ArcsFold.ArcsMJ.FitAssembly := by
  intro hKer ψ0 hψ hsupp Bd hBd j
  obtain ⟨CF, X0, hKerF⟩ := hKer ψ0 hψ hsupp j
  refine ⟨max CF 1, max (Real.exp 1) ((max X0 1) ^ (3 : ℕ)),
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _), ?_⟩
  intro x M N lam hx hM hN hlam
  obtain ⟨hΛ, hMNpos, hX⟩ := scale_threshold X0 Bd x M N hBd.le hx hM hN
  obtain ⟨F, hFc, hFd, hFi, hId⟩ := hKerF (Real.log x ^ Bd) (M * N) lam hΛ hX hlam
  refine ⟨hΛ, hMNpos, F, hFc, ?_, hFi, ?_⟩
  · intro v s
    exact (hFd v s).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left CF 1) (by positivity)) (by positivity))
  · intro w w' hw hw16 hw' hw16'
    exact ⟨integrable_phases F (M * N) w w' hFi
      (lt_of_lt_of_le (by norm_num) hw) (lt_of_lt_of_le (by norm_num) hw'),
      hId w w' hw hw16 hw' hw16'⟩

end FoldFit810
