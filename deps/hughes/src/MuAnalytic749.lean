import MsChain

/-!
# unit probe 3: the zero-free box for `ζ` near `s = 1` (MuKF n10, top-level audit's route)

`∃ δ0 ∈ (0, 1/2], ∃ C0, ∀ s, 1 - δ0 ≤ Re s ≤ 2, |Im s| ≤ 11 →
 (s ≠ 1 → ζ(s) ≠ 0) ∧ ‖update (ζ⁻¹) 1 0 s‖ ≤ C0`, by compactness, `δ0` not explicit.
-/

open Complex Set Metric ArcsMSCore ArcsMSChain

namespace MuAnalytic749

theorem invZ_eq :
    invZ =
      fun s => (s - 1) / DirichletCharacter.LFunctionTrivChar₁ 1 s := by
  change Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0 = _
  ext s
  rcases eq_or_ne s 1 with rfl | hs
  · simp
  · rw [Function.update_of_ne hs]
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
    have hL : DirichletCharacter.LFunctionTrivChar 1 s = riemannZeta s := by
      simp [DirichletCharacter.LFunctionTrivChar]
    rw [hL]
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [div_mul_eq_div_div, div_self hs1, one_div]

lemma g_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
  have hL : DirichletCharacter.LFunctionTrivChar 1 s = riemannZeta s := by
    simp [DirichletCharacter.LFunctionTrivChar]
  rw [hL]

lemma g_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [g_eq h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

/-- The zero-free box `[1 - δ0, 2] × [-11, 11]` for `ζ`, with a bound for `update (ζ⁻¹) 1 0`. -/
theorem boxZeta : BoxZeta := by
  have hgc : Continuous (DirichletCharacter.LFunctionTrivChar₁ 1) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous
  have hKc : IsCompact ((fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-11) 11) :=
    isCompact_Icc.image (by fun_prop)
  have hU : IsOpen {s : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0} :=
    isOpen_ne_fun hgc continuous_const
  have hKU : (fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-11) 11 ⊆
      {s : ℂ | DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0} := by
    rintro _ ⟨τ, -, rfl⟩
    apply g_ne_zero_of_one_le_re
    simp
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open hU hKU
  have hδ0pos : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ0le : min δ (1 / 2) ≤ δ := min_le_left _ _
  have hδ0half : min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hgbox : ∀ s : ℂ, 1 - min δ (1 / 2) ≤ s.re → |s.im| ≤ 11 →
      DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
    intro s h1 h2
    by_cases hre : 1 ≤ s.re
    · exact g_ne_zero_of_one_le_re hre
    · push_neg at hre
      have hmem : (1 : ℂ) + (s.im : ℂ) * I ∈
          (fun τ : ℝ => (1 : ℂ) + (τ : ℂ) * I) '' Icc (-11) 11 := ⟨s.im, abs_le.mp h2, rfl⟩
      have hdist : dist s ((1 : ℂ) + (s.im : ℂ) * I) ≤ δ := by
        have e : s - ((1 : ℂ) + (s.im : ℂ) * I) = ((s.re - 1 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [Complex.dist_eq, e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      exact hδU (Metric.mem_cthickening_of_dist_le _ _ _ _ hmem hdist)
  have hBc : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hBg : ∀ s ∈ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
      (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11),
      DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
    apply hgbox
    · simpa using hx1
    · simpa using abs_le.mpr ⟨hy1, hy2⟩
  have hcont : ContinuousOn (fun s : ℂ => (s - 1) / DirichletCharacter.LFunctionTrivChar₁ 1 s)
      ((fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
        (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11)) :=
    ContinuousOn.div (by fun_prop) hgc.continuousOn hBg
  obtain ⟨C0, hC0⟩ := hBc.exists_bound_of_continuousOn hcont
  refine ⟨min δ (1 / 2), hδ0pos, hδ0half, C0, fun s h1 h2 h3 => ⟨fun hs1 hz => ?_, ?_⟩⟩
  · have := hgbox s h1 h3
    rw [g_eq hs1, hz, mul_zero] at this
    exact this rfl
  · have hsB : s ∈ (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
        (Icc (1 - min δ (1 / 2)) 2 ×ˢ Icc (-11) 11) :=
      ⟨(s.re, s.im), ⟨⟨h1, h2⟩, abs_le.mp h3⟩, Complex.re_add_im s⟩
    rw [invZ_eq]
    exact hC0 s hsB

theorem invZ_differentiableAt {s : ℂ} (hs : s = 1 ∨ riemannZeta s ≠ 0) :
    DifferentiableAt ℂ invZ s := by
  rw [invZ_eq]
  apply DifferentiableAt.div (by fun_prop)
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) s)
  by_cases h1 : s = 1
  · subst h1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [g_eq h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (hs.resolve_left h1)

/-- The exact frozen ShiftMu, assuming exactly ShiftG. -/
theorem shiftMu (hShift : ShiftG) : ShiftMu := by
  intro σ₁ α h y T hσ hσα hh hy hT hzero
  apply hShift invZ σ₁ α h y T hσ hσα hh hy hT
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply invZ_differentiableAt
  by_cases h1 : s = 1
  · exact Or.inl h1
  · exact Or.inr (hzero s hs h1)

end MuAnalytic749
