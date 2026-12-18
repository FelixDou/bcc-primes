import MainM4

/-!
Proof of `MainM4.M4` (node n10 of Main).

First conjunct: the twelve closed pins of `MainM4.DefsPins`.
Second conjunct: for smooth compactly supported real `ψ`, cast `ψ` to `ℂ`, form the
Schwartz map `F` (`HasCompactSupport.toSchwartzMap`), take `g = 𝓕 F` (a Schwartz map),
`G0 = ∫ ‖g‖`, `G1 = ∫ |v| ‖g‖`. Pointwise inversion is `fourierInv_fourier_eq`; the tail
bound is Markov's inequality on `{v | V < |v|}` for every `V > 0`.
The frozen file is imported unchanged; nothing in it is restated.
-/

open MeasureTheory Set
open scoped ContDiff FourierTransform

namespace M4Proof

/-! ### The bump and the closed pins -/

lemma bump_eq_zero (s : ℝ) (hs : 1 ≤ |s|) : MainM4.bump s = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have h := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg s) |>.2 hs
  nlinarith [sq_abs s]

lemma bump_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) MainM4.bump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma bump_compact : HasCompactSupport MainM4.bump := by
  apply HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc
  intro s hs
  apply bump_eq_zero
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · exact (by linarith : 1 ≤ -s).trans (neg_le_abs s)
  · exact hs.le.trans (le_abs_self s)

lemma bump_at_zero : MainM4.bump 0 = Real.exp (-1) := by
  norm_num [MainM4.bump, expNegInvGlue]

lemma bump_at_half : MainM4.bump (1 / 2) = Real.exp (-4 / 3) := by
  norm_num [MainM4.bump, expNegInvGlue]

lemma psirep_zero : Clean.PsiRep (fun _ : ℝ => 0) (fun _ : ℝ => (0 : ℂ)) 0 0 := by
  refine ⟨integrable_zero _ _ _, ?_, ?_, ?_⟩
  · intro s; simp
  · simp
  · intro V _; simp

lemma psirep_one_fails (G0 G1 : ℝ) :
    ¬ Clean.PsiRep (fun _ : ℝ => 1) (fun _ : ℝ => (0 : ℂ)) G0 G1 := by
  rintro ⟨_, h, _, _⟩
  have := h 0
  simp at this

theorem pins : MainM4.DefsPins := by
  refine ⟨rfl, WithTop.coe_lt_top _, fun ψ => contDiff_infty, bump_smooth, bump_compact,
    bump_at_zero, bump_at_half, ?_, bump_eq_zero, fun G => div_zero G, psirep_zero,
    psirep_one_fails⟩
  rw [bump_at_zero]; exact Real.exp_pos _

/-! ### The representation -/

theorem rep : ∀ ψ : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) ψ → HasCompactSupport ψ →
    ∃ (g : ℝ → ℂ) (G0 G1 : ℝ), Clean.PsiRep ψ g G0 G1 := by
  intro ψ hs hc
  let F : SchwartzMap ℝ ℂ :=
    (hc.comp_left (g := fun x : ℝ ↦ (x : ℂ)) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hs)
  have hF : ∀ s, F s = (ψ s : ℂ) := fun s => rfl
  let S : SchwartzMap ℝ ℂ := 𝓕 F
  have hmom : Integrable (fun v : ℝ ↦ |v| * ‖S v‖) := by
    simpa only [pow_one, Real.norm_eq_abs] using S.integrable_pow_mul volume 1
  refine ⟨S, ∫ v : ℝ, ‖S v‖, ∫ v : ℝ, |v| * ‖S v‖, S.integrable, ?_, le_rfl, ?_⟩
  · intro s
    have hi := congrArg (fun f : SchwartzMap ℝ ℂ ↦ f s)
      (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) F)
    change (𝓕⁻ S) s = F s at hi
    rw [hF, SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
    rw [← hi]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm (S v)]
    congr 2
    push_cast
    ring
  · intro V hV
    apply (le_div_iff₀ hV).mpr
    rw [mul_comm, ← integral_const_mul]
    calc
      (∫ v in {v : ℝ | V < |v|}, V * ‖S v‖) ≤
          ∫ v in {v : ℝ | V < |v|}, |v| * ‖S v‖ := by
        apply setIntegral_mono_on
          ((S.integrable (μ := volume)).norm.const_mul V).integrableOn
          hmom.integrableOn
          (measurableSet_lt measurable_const measurable_id.abs)
        intro v hv
        exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)
      _ ≤ ∫ v : ℝ, |v| * ‖S v‖ := setIntegral_le_integral hmom
        (Filter.Eventually.of_forall (fun v ↦ mul_nonneg (abs_nonneg v) (norm_nonneg _)))

/-! ### M4 -/

theorem main : MainM4.M4 := ⟨pins, rep⟩

end M4Proof
