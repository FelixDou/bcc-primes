import FoldKerInvSlices800806
import ArcsFoldPlan

open MeasureTheory Complex Real Set FoldKer792806 FoldKer800806
namespace FoldKerMixed806

theorem param_deriv_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P → ℝ → ℂ) (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ => deriv (H p.1) p.2) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun p : P × ℝ => fun t : ℝ => H p.1 t)) :=
    hH.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd := hu.fderiv (f := fun p : P × ℝ => fun t : ℝ => H p.1 t)
    (g := fun p : P × ℝ => p.2) contDiff_snd
    (show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) by simp)
  simpa only [deriv] using hd.clm_apply (contDiff_const (c := (1 : ℝ)))

theorem param_iterated_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (n : ℕ) (H : P → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ => iteratedDeriv n (H p.1) p.2) := by
  induction n generalizing H with
  | zero => exact hH
  | succ n ih =>
    simpa only [iteratedDeriv_succ'] using
      ih (fun p t => deriv (H p) t) (param_deriv_smooth H hH)

noncomputable def mixedPhase (p : Params) (u v : ℝ) : ℝ :=
  U p.1 p.2.1 p.2.2.1 * u * E (p.2.2.2.2*u) +
    Real.exp (p.1+p.2.2.2.2*u+p.2.2.1*p.2.1) * v * E (p.2.2.1*p.2.2.2.2*v)

noncomputable def normalized (φ ψ : ℝ → ℝ) (p : Params) (u v : ℝ) : ℂ :=
  (amplitude φ ψ (p.1+p.2.2.2.2*u) (p.2.1+p.2.2.2.2*v) p.2.2.1 : ℝ) *
    Complex.exp (2*Real.pi*I*(p.2.2.2.1*mixedPhase p u v : ℝ))

theorem normalized_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => normalized φ ψ p.1.1 p.1.2 p.2) := by
  have ha := (amplitude_smooth φ ψ hφ hψ).comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ =>
      (p.1.1.1+p.1.1.2.2.2.2*p.1.2,p.1.1.2.1+p.1.1.2.2.2.2*p.2,p.1.1.2.2.1)) from by fun_prop)
  have hE1 := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => p.1.1.2.2.2.2*p.1.2) from by fun_prop)
  have hE2 := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => p.1.1.2.2.1*p.1.1.2.2.2.2*p.2) from by fun_prop)
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => U p.1.1.1 p.1.1.2.1 p.1.1.2.2.1) := by
    unfold U
    have he := E_smooth.comp
      (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => p.1.1.2.2.1*p.1.1.2.1) from by fun_prop)
    fun_prop
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ =>
      p.1.1.2.2.2.1 * mixedPhase p.1.1 p.1.2 p.2) := by
    unfold mixedPhase
    fun_prop
  unfold normalized
  exact (Complex.ofRealCLM.contDiff.comp ha).mul
    (((contDiff_const (c := (2*Real.pi*I : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp hp)).cexp)

theorem param_mixed_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P → ℝ → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : (P × ℝ) × ℝ => H p.1.1 p.1.2 p.2))
    (j1 j2 : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : P =>
      iteratedDeriv j1 (fun u => iteratedDeriv j2 (H p u) 0) 0) := by
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun p : (P × ℝ) × ℝ =>
      iteratedDeriv j2 (H p.1.1 p.1.2) p.2) :=
    param_iterated_smooth j2 (fun p : P × ℝ => H p.1 p.2) hH
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ => (p,(0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ =>
      iteratedDeriv j2 (H p.1 p.2) 0) := hi.comp hc
  have ho : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ =>
      iteratedDeriv j1 (fun u => iteratedDeriv j2 (H p.1 u) 0) p.2) :=
    param_iterated_smooth j1 (fun p u => iteratedDeriv j2 (H p u) 0) he
  have hc' : ContDiff ℝ (⊤ : ℕ∞) (fun p : P => (p,(0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  exact ho.comp hc'

theorem normalized_mixed_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (j1 j2 : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Params =>
      iteratedDeriv j1 (fun u => iteratedDeriv j2 (normalized φ ψ p u) 0) 0) :=
  param_mixed_smooth (normalized φ ψ) (normalized_smooth φ ψ hφ hψ) j1 j2

theorem normalized_bound (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (R : ℝ) (j1 j2 : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ p : Params,
      p.1 ∈ Icc (Real.log (1/2)) (Real.log 32) → p.2.1 ∈ Icc (-(2*R)) (2*R) →
      p.2.2.1 ∈ Icc 0 1 → p.2.2.2.1 ∈ Icc (-1) 1 → p.2.2.2.2 ∈ Icc 0 1 →
      ‖iteratedDeriv j1 (fun u => iteratedDeriv j2 (normalized φ ψ p u) 0) 0‖ ≤ C := by
  let S : Set Params := (Icc (Real.log (1/2)) (Real.log 32)).prod
    ((Icc (-(2*R)) (2*R)).prod ((Icc 0 1).prod ((Icc (-1) 1).prod (Icc 0 1))))
  have hS : IsCompact S := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (normalized_mixed_smooth φ ψ hφ hψ j1 j2).continuous.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro p hz hq he ht hd
  exact (hC p ⟨hz,hq,he,ht,hd⟩).trans (by linarith [le_max_left C 0])

end FoldKerMixed806
