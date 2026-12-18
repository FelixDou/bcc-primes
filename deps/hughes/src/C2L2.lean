import C2Char
namespace C2P
open CleanC2 MeasureTheory Set
open scoped BigOperators

lemma inner_toLp {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ t, g t * star (f t) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t ht ht'
  simp [ht, ht', RCLike.inner_apply]

lemma norm_toLp_sq {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  calc
    ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = inner ℂ (hf.toLp f) (hf.toLp f) := by
      simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)).symm
    _ = ∫ t, f t * star (f t) ∂μ := inner_toLp hf hf
    _ = ((∫ t, ‖f t‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f t)
        simpa only [RCLike.inner_apply, starRingEnd_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using h)

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

lemma char_mem (n : ℤ) : MemLp (fun t : ℝ => e (t * (n:ℝ))) 2 unitMeasure := by
  letI : IsFiniteMeasure unitMeasure := by unfold unitMeasure; infer_instance
  apply MemLp.of_bound ((e_cont.comp (by fun_prop)).aestronglyMeasurable) 1
  exact Filter.Eventually.of_forall (fun t => by change ‖e (t * (n:ℝ))‖ ≤ 1; rw [e_norm])

noncomputable def charL2 (n : ℤ) : Lp ℂ 2 unitMeasure :=
  (char_mem n).toLp (fun t => e (t * (n:ℝ)))

lemma char_orthonormal : Orthonormal ℂ charL2 := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [charL2, charL2, inner_toLp]
  have heq : (fun t : ℝ => e (t * (j:ℝ)) * star (e (t * (i:ℝ)))) = phase i j := by
    funext t; rw [phase_split]; ring
  rw [heq]
  change (∫ t in Icc (0:ℝ) 1, phase i j t) = if i=j then 1 else 0
  rw [integral_phase_Icc]
  by_cases h : i=j
  · subst j; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma bessel_unit (W : Finset ℤ) {f : ℝ → ℂ} (hf : MemLp f 2 unitMeasure) :
    (∑ a ∈ W, ‖∫ t in Icc (0:ℝ) 1, f t * e (-(t * (a:ℝ)))‖ ^ 2) ≤
      ∫ t in Icc (0:ℝ) 1, ‖f t‖ ^ 2 := by
  have hh := char_orthonormal.sum_inner_products_le (hf.toLp f) (s := W)
  simp only [charL2, inner_toLp, e_star] at hh
  rw [norm_toLp_sq] at hh
  exact hh

lemma bessel (W : Finset ℤ) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Icc 0 1) {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict S)) :
    (∑ a ∈ W, ‖∫ t in S, f t * e (-(t * (a:ℝ)))‖ ^ 2) ≤
      ∫ t in S, ‖f t‖ ^ 2 := by
  have hg : MemLp (S.indicator f) 2 unitMeasure :=
    MemLp.mono_measure Measure.restrict_le_self
      ((memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hf)
  have hh := bessel_unit W hg
  have hint (g : ℝ → ℂ) :
      (∫ t in Icc (0:ℝ) 1, S.indicator g t) = ∫ t in S, g t := by
    rw [setIntegral_indicator hS, inter_eq_right.mpr hsub]
  have he : (∫ t in Icc (0:ℝ) 1, ‖S.indicator f t‖ ^ 2) = ∫ t in S, ‖f t‖ ^ 2 := by
    have hfun : (fun t => ‖S.indicator f t‖ ^ 2) = S.indicator (fun t => ‖f t‖ ^ 2) := by
      funext t; by_cases ht : t ∈ S <;> simp [ht]
    rw [hfun, setIntegral_indicator hS, inter_eq_right.mpr hsub]
  rw [he] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro a ha
  congr 2
  rw [← hint]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by by_cases ht : t ∈ S <;> simp [ht])

end C2P
