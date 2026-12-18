import FoldKerInvAssembly806
import FoldKerInvMoments806

open MeasureTheory Complex Real Set
open scoped Topology
namespace FoldKer800806

noncomputable def E (x : ℝ) : ℝ := dslope Real.exp 0 x

theorem E_mul (x : ℝ) : x * E x = Real.exp x - 1 := by
  simpa [E, smul_eq_mul] using sub_smul_dslope Real.exp 0 x

theorem E_smooth : ContDiff ℝ (⊤ : ℕ∞) E := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨p, hp⟩ := analyticAt_rexp (x := 0)
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · have hh : (fun t : ℝ => (Real.exp t - 1) / t) =ᶠ[𝓝 x] E := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      simp [E, dslope_of_ne Real.exp ht, slope_def_field, div_eq_mul_inv]
    exact (show ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => (Real.exp t - 1) / t) x from by
      fun_prop (disch := exact hx)).congr_of_eventuallyEq hh.symm

noncomputable def U (z q e : ℝ) : ℝ := q * Real.exp z * E (e*q)

theorem U_at_inv {X : ℝ} (hX : X ≠ 0) (z q : ℝ) :
    U z q X⁻¹ = X * Real.exp z * (Real.exp (q/X)-1) := by
  have h := E_mul (X⁻¹*q)
  rw [div_eq_inv_mul] at ⊢
  unfold U
  calc
    q * Real.exp z * E (X⁻¹*q) = X * Real.exp z * ((X⁻¹*q)*E (X⁻¹*q)) := by
      field_simp
    _ = _ := by rw [h]


abbrev Params := ℝ × ℝ × ℝ × ℝ × ℝ

noncomputable def amplitude (φ ψ : ℝ → ℝ) (z q e : ℝ) : ℝ :=
  φ (Real.exp z) * φ (Real.exp (z+e*q)) * ψ (U z q e)

noncomputable def normalizedZ (φ ψ : ℝ → ℝ) (p : Params) (t : ℝ) : ℂ :=
  (amplitude φ ψ (p.1+p.2.2.2.2*t) p.2.1 p.2.2.1 : ℝ) *
    Complex.exp (2*Real.pi*I* (p.2.2.2.1 * U p.1 p.2.1 p.2.2.1 * t *
      E (p.2.2.2.2*t) : ℝ))

noncomputable def normalizedQ (φ ψ : ℝ → ℝ) (p : Params) (t : ℝ) : ℂ :=
  (amplitude φ ψ p.1 (p.2.1+p.2.2.2.2*t) p.2.2.1 : ℝ) *
    Complex.exp (2*Real.pi*I* (p.2.2.2.1 * Real.exp (p.1+p.2.2.1*p.2.1) * t *
      E (p.2.2.1*p.2.2.2.2*t) : ℝ))

theorem amplitude_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => amplitude φ ψ p.1 p.2.1 p.2.2) := by
  unfold amplitude U
  have hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => E (p.2.2*p.2.1)) :=
    E_smooth.comp (by fun_prop)
  fun_prop

theorem normalizedZ_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (normalizedZ φ ψ)) := by
  have ha := (amplitude_smooth φ ψ hφ hψ).comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ =>
      (p.1.1+p.1.2.2.2.2*p.2,p.1.2.1,p.1.2.2.1)) from by fun_prop)
  have he := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => p.1.2.2.2.2*p.2) from by fun_prop)
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => U p.1.1 p.1.2.1 p.1.2.2.1) := by
    unfold U
    have hE := E_smooth.comp
      (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => p.1.2.2.1*p.1.2.1) from by fun_prop)
    fun_prop
  unfold normalizedZ Function.uncurry
  exact (Complex.ofRealCLM.contDiff.comp ha).mul
    (((contDiff_const (c := (2*π*I : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp ((by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Params × ℝ => p.1.2.2.2.1 * U p.1.1 p.1.2.1 p.1.2.2.1 * p.2)).mul he))).cexp)

theorem normalizedQ_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (normalizedQ φ ψ)) := by
  have ha := (amplitude_smooth φ ψ hφ hψ).comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ =>
      (p.1.1,p.1.2.1+p.1.2.2.2.2*p.2,p.1.2.2.1)) from by fun_prop)
  have he := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => p.1.2.2.1*p.1.2.2.2.2*p.2) from by fun_prop)
  unfold normalizedQ Function.uncurry
  exact (Complex.ofRealCLM.contDiff.comp ha).mul
    (((contDiff_const (c := (2*π*I : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp ((by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Params × ℝ => p.1.2.2.2.1 * Real.exp (p.1.1+p.1.2.2.1*p.1.2.1) * p.2)).mul he))).cexp)

theorem joint_deriv_smooth (H : Params → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => deriv (H p.1) p.2) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun p : Params × ℝ => fun t : ℝ => H p.1 t)) :=
    hH.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd := hu.fderiv (f := fun p : Params × ℝ => fun t : ℝ => H p.1 t)
    (g := fun p : Params × ℝ => p.2) contDiff_snd
    (show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) by simp)
  have ha := hd.clm_apply (contDiff_const (c := (1 : ℝ)))
  simpa only [deriv] using ha

theorem joint_iterated_smooth (n : ℕ) (H : Params → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => iteratedDeriv n (H p.1) p.2) := by
  induction n generalizing H with
  | zero => exact hH
  | succ n ih =>
    have hd := joint_deriv_smooth H hH
    simpa only [iteratedDeriv_succ'] using ih (fun p t => deriv (H p) t) hd

theorem normalized_bounds (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (R : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : Params,
      p.1 ∈ Icc (Real.log (1/2)) (Real.log 32) → p.2.1 ∈ Icc (-(2*R)) (2*R) →
      p.2.2.1 ∈ Icc 0 1 → p.2.2.2.1 ∈ Icc (-1) 1 → p.2.2.2.2 ∈ Icc 0 1 →
      ‖iteratedDeriv n (normalizedZ φ ψ p) 0‖ ≤ C ∧
      ‖iteratedDeriv n (normalizedQ φ ψ p) 0‖ ≤ C := by
  let S : Set Params := (Icc (Real.log (1/2)) (Real.log 32)).prod
    ((Icc (-(2*R)) (2*R)).prod ((Icc 0 1).prod ((Icc (-1) 1).prod (Icc 0 1))))
  have hS : IsCompact S := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hz := (joint_iterated_smooth n _ (normalizedZ_smooth φ ψ hφ hψ)).continuous.comp
    (show Continuous (fun p : Params => (p,(0 : ℝ))) from by fun_prop)
  have hq := (joint_iterated_smooth n _ (normalizedQ_smooth φ ψ hφ hψ)).continuous.comp
    (show Continuous (fun p : Params => (p,(0 : ℝ))) from by fun_prop)
  obtain ⟨Cz,hCz⟩ := hS.exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨Cq,hCq⟩ := hS.exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max 0 (max Cz Cq), le_max_left _ _, ?_⟩
  intro p hpz hpq hpe hpt hpd
  have hp : p ∈ S := ⟨hpz,hpq,hpe,hpt,hpd⟩
  exact ⟨(hCz p hp).trans ((le_max_left Cz Cq).trans (le_max_right _ _)),
    (hCq p hp).trans ((le_max_right Cz Cq).trans (le_max_right _ _))⟩


end FoldKer800806
