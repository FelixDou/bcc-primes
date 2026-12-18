import FoldKerInvSlices800806

open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806

theorem integral_norm_le_box (f : ℝ → ℂ) {a b B : ℝ} (hab : a ≤ b)
    (hzero : ∀ x, x ∉ Icc a b → f x = 0) (hb : ∀ x, ‖f x‖ ≤ B) :
    (∫ x : ℝ, ‖f x‖) ≤ B*(b-a) := by
  have he : (∫ x in Icc a b, ‖f x‖) = ∫ x : ℝ, ‖f x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, norm_zero])
  have hi := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (f := fun x => ‖f x‖)
    (s := Icc a b) isCompact_Icc.measure_lt_top
    (fun x hx => by simpa only [Real.norm_eq_abs, abs_norm] using hb x)
  rw [he, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _)),
    Real.volume_real_Icc_of_le hab] at hi
  exact hi

theorem norm_angular_le_box (f : ℝ → ℂ) {a b B : ℝ} (hab : a ≤ b)
    (hzero : ∀ x, x ∉ Icc a b → f x = 0) (hb : ∀ x, ‖f x‖ ≤ B) (v : ℝ) :
    ‖angular f v‖ ≤ (2*π)⁻¹*B*(b-a) := by
  rw [angular_eq, norm_mul, norm_inv]
  have hn : ‖(2*π : ℂ)‖ = 2*π := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.norm_of_nonneg (show (0 : ℝ) ≤ 2*π by positivity)
  rw [hn]
  have hi : ‖∫ x : ℝ, f x * Complex.exp (-((v : ℂ)*x*I))‖ ≤ B*(b-a) := by
    have he : (∫ x in Icc a b, f x * Complex.exp (-((v : ℂ)*x*I))) =
        ∫ x : ℝ, f x * Complex.exp (-((v : ℂ)*x*I)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, zero_mul])
    rw [← he]
    have hh := norm_setIntegral_le_of_norm_le_const
      (μ := (volume : Measure ℝ)) (s := Icc a b)
      (f := fun x => f x * Complex.exp (-((v : ℂ)*x*I)))
      isCompact_Icc.measure_lt_top (fun x hx => by
        simpa [norm_mul, Complex.norm_exp] using hb x)
    rwa [Real.volume_real_Icc_of_le hab] at hh
  calc
    (2*π)⁻¹ * ‖∫ x : ℝ, f x * Complex.exp (-((v : ℂ)*x*I))‖ ≤
      (2*π)⁻¹*(B*(b-a)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

theorem angular_const_mul (f : ℝ → ℂ) (c : ℂ) (v : ℝ) :
    angular (fun x => c*f x) v = c*angular f v := by
  simp only [angular_eq]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring

/-- One pure moment uses only the inner derivative and a compact outer interval. -/
theorem doubleAngular_inner_moment (K : ℝ → ℝ → ℂ) {a b c d B : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K))
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0)
    (n : ℕ) (hbound : ∀ z q : ℝ, ‖iteratedDeriv n (fun z => K z q) z‖ ≤ B)
    (v s : ℝ) :
    |s|^n * ‖doubleAngular K v s‖ ≤ (2*π)⁻¹*((2*π)⁻¹*B*(b-a))*(d-c) := by
  let A : ℝ → ℂ := fun q => angular (fun z => K z q) s
  have hA : ∀ q : ℝ, ‖(s : ℂ)^n*A q‖ ≤ (2*π)⁻¹*B*(b-a) := by
    intro q
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hs : ContDiff ℝ n (fun z => K z q) :=
      (hKs.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hc : HasCompactSupport (fun z => K z q) :=
      HasCompactSupport.intro isCompact_Icc (fun z h => hz z q h)
    calc
      |s|^n * ‖A q‖ ≤ (2*π)⁻¹*∫ z : ℝ, ‖iteratedDeriv n (fun z => K z q) z‖ :=
        angular_moment_le n hs hc s
      _ ≤ (2*π)⁻¹*(B*(b-a)) := mul_le_mul_of_nonneg_left
        (integral_norm_le_box _ hab
          (fun z h => iterated_zero_outside isClosed_Icc (fun z h => hz z q h) n h)
          (fun z => hbound z q)) (by positivity)
      _ = _ := by ring
  have hA0 : ∀ q, q ∉ Icc c d → (s : ℂ)^n*A q = 0 := by
    intro q h
    dsimp [A]
    rw [partial_angular_zero K hq h, mul_zero]
  have hh := norm_angular_le_box (fun q => (s : ℂ)^n*A q) hcd hA0 hA v
  rw [angular_const_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

end FoldKer800806
