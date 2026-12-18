import ContourTools746

namespace ArcsMSTrunc746

open ArcsMSCore ArcsMSChain Complex MeasureTheory

/-- The tail of the Cauchy majorant is at most `2/T`. -/
lemma pi_sub_arctan_le {T : ℝ} (hT : 0 < T) : Real.pi - 2 * Real.arctan T ≤ 2 / T := by
  have h1 : Real.pi - 2 * Real.arctan T = 2 * Real.arctan T⁻¹ := by
    rw [Real.arctan_inv_of_pos hT]; ring
  have h2 : Real.arctan T⁻¹ ≤ T⁻¹ := by
    have hpos : 0 < Real.arctan T⁻¹ := Real.arctan_pos.mpr (inv_pos.mpr hT)
    have := Real.lt_tan hpos (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan] at this
    exact this.le
  rw [h1, div_eq_mul_inv]
  linarith

/-- The exact integral of the majorant over the complement of `(-T,T]`. -/
lemma integral_compl_inv_one_add_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹ = Real.pi - 2 * Real.arctan T := by
  have hS : ∫ t in Set.Ioc (-T) T, (1 + t ^ 2)⁻¹ = 2 * Real.arctan T := by
    rw [← intervalIntegral.integral_of_le (by linarith), integral_inv_one_add_sq,
      Real.arctan_neg]
    ring
  have := integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq, hS] at this
  linarith

/-- Frozen generic truncation estimate, using only the frozen kernel domination input. -/
theorem main (hK : KernelDom) : TruncG := by
  intro G α h y T M hα1 hα2 hh0 hh1 hy hT hGcont hGbound
  have hM : 0 ≤ M := (norm_nonneg _).trans (hGbound 0)
  set C : ℝ := M * y ^ α * (16 / h) with hC
  have hCnn : 0 ≤ C := by positivity
  set f : ℝ → ℂ := fun t => FG G h y ((α : ℂ) + (t : ℂ) * I) with hf
  have hbound : ∀ t : ℝ, ‖f t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    intro t
    have hb := ArcsMSContour746.norm_fg_le hK hh0 hh1 hα1 hα2 hy (hGbound t)
    have h16 : 16 / (h * (1 + t ^ 2)) = (16 / h) * (1 + t ^ 2)⁻¹ := by
      field_simp
    calc
      ‖f t‖ ≤ M * y ^ α * (16 / (h * (1 + t ^ 2))) := hb
      _ = C * (1 + t ^ 2)⁻¹ := by rw [h16, hC]; ring
  have hcont : Continuous f := by
    have hlin : Continuous (fun t : ℝ => (α : ℂ) + (t : ℂ) * I) := by fun_prop
    have hy' : Continuous (fun t : ℝ => (y : ℂ) ^ ((α : ℂ) + (t : ℂ) * I)) :=
      hlin.const_cpow (Or.inl (by exact_mod_cast hy.ne'))
    have hk : Continuous (fun t : ℝ => ker h ((α : ℂ) + (t : ℂ) * I)) := by
      unfold ker
      apply Continuous.div
      · have hb : (((1 + h : ℝ)) : ℂ) ≠ 0 := by
          have : (0 : ℝ) < 1 + h := by linarith
          exact_mod_cast this.ne'
        exact ((hlin.add continuous_const).const_cpow (Or.inl hb)).sub continuous_const
      · fun_prop
      · intro t
        have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
        have hs0 : (α : ℂ) + (t : ℂ) * I ≠ 0 := by
          intro heq
          have := congrArg Complex.re heq
          simp at this
          linarith
        have hs1 : (α : ℂ) + (t : ℂ) * I + 1 ≠ 0 := by
          intro heq
          have := congrArg Complex.re heq
          simp at this
          linarith
        exact mul_ne_zero (mul_ne_zero hh' hs0) hs1
    exact (hGcont.mul hy').mul hk
  have hg : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  have hint : Integrable f :=
    hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hsplit : (∫ t : ℝ, f t) - vertG G α h y T =
      ∫ t in (Set.Ioc (-T) T)ᶜ, f t := by
    have hv : vertG G α h y T = ∫ t in Set.Ioc (-T) T, f t := by
      unfold vertG
      rw [intervalIntegral.integral_of_le (by linarith)]
    rw [hv, ← integral_add_compl measurableSet_Ioc hint]
    ring
  have htail : ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ ≤ C * (Real.pi - 2 * Real.arctan T) := by
    calc
      ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ ≤
          ∫ t in (Set.Ioc (-T) T)ᶜ, C * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hg.integrableOn (Filter.Eventually.of_forall hbound)
      _ = C * (Real.pi - 2 * Real.arctan T) := by
        rw [integral_const_mul, integral_compl_inv_one_add_sq hT]
  have harc := pi_sub_arctan_le hT
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : (1 / (2 * Real.pi)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  rw [← mul_sub, norm_mul, hsplit]
  have hn : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn]
  have hT2 : C * (Real.pi - 2 * Real.arctan T) ≤ C * (2 / T) :=
    mul_le_mul_of_nonneg_left harc hCnn
  have hfinal : C * (2 / T) = 32 * M * y ^ α / (h * T) := by
    rw [hC]
    field_simp
    ring
  calc
    1 / (2 * Real.pi) * ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖
        ≤ 1 * ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ :=
      mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    _ ≤ C * (2 / T) := by rw [one_mul]; linarith
    _ = 32 * M * y ^ α / (h * T) := hfinal

end ArcsMSTrunc746
