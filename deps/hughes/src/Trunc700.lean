import ZsRoute

/-!
# Truncation (n39, the paper line 1093) from KernelDom (n36)

`‖(1/2π) ∫_ℝ F(α+it) dt - (1/2π) ∫_{-T}^{T} F(α+it) dt‖ ≤ 32 (1 + 1/(α-1)) y^α / (h T)`.

Proof: `‖ζ(s)‖ ≤ ∑ (n+1)^{-σ} ≤ 1 + ∫_1^∞ x^{-σ} dx = 1 + 1/(σ-1)` for `Re s = σ > 1`;
`‖y^s‖ = y^α`; `KernelDom`; so `‖F(α+it)‖ ≤ C (1+t²)⁻¹` with `C = (1 + 1/(α-1)) y^α 16/h`.
Hence the integrand is integrable, the difference is the integral over the complement of `(-T, T]`,
and `∫_{|t|>T} (1+t²)⁻¹ = π - 2 arctan T = 2 arctan(1/T) ≤ 2/T`; the factor `1/(2π) ≤ 1` is dropped.
-/

namespace Trunc700

open ArcsZS ArcsZSPlan ArcsZSRoute Complex MeasureTheory

/-- `n ↦ (n + 1)^(-σ)` is summable for `σ > 1`. -/
lemma summable_shift {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
  have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := Real.summable_nat_rpow.mpr (by linarith)
  have h1 := (summable_nat_add_iff 1).mpr h0
  refine h1.congr ?_
  intro n
  push_cast
  rfl

/-- The real series: `∑' n, (n + 1)^(-σ) ≤ 1 + 1/(σ - 1)` for `σ > 1`. -/
lemma tsum_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  rw [(summable_shift hσ).tsum_eq_zero_add]
  have hfirst : ((((0 : ℕ) : ℝ) + 1) ^ (-σ)) = 1 := by simp
  rw [hfirst]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro a ha b hb hab
    simp only [Set.mem_Ici, Nat.cast_one] at ha hb
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hab (by linarith)
  have hint : IntegrableOn (fun x : ℝ => x ^ (-σ)) (Set.Ioi ((1 : ℕ) : ℝ)) := by
    rw [Nat.cast_one]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hnn : ∀ t ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ (fun x : ℝ => x ^ (-σ)) t := by
    intro t ht
    simp only [Set.mem_Ioi, Nat.cast_one] at ht
    exact Real.rpow_nonneg (by linarith) _
  have key := AntitoneOn.tsum_comp_add_le_integral 1 hanti hint hnn
  have hval : ∫ x in Set.Ioi ((1 : ℕ) : ℝ), x ^ (-σ) = 1 / (σ - 1) := by
    rw [Nat.cast_one, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
    have hne : (-σ + 1) ≠ 0 := by linarith
    have hne' : (σ - 1) ≠ 0 := by linarith
    field_simp
    ring
  have heq : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-σ) =
      ∑' n : ℕ, (fun x : ℝ => x ^ (-σ)) ((n + 1 + 1 : ℕ) : ℝ) := by
    congr 1
    ext n
    push_cast
    ring_nf
  have key' : ∑' n : ℕ, (fun x : ℝ => x ^ (-σ)) ((n + 1 + 1 : ℕ) : ℝ) ≤ 1 / (σ - 1) := by
    rw [← hval]
    exact key
  linarith [key', heq]

/-- `‖ζ(s)‖ ≤ 1 + 1/(Re s - 1)` for `Re s > 1` (the absolute series). -/
lemma norm_zeta_le {s : ℂ} (hs : 1 < s.re) : ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ = ((n : ℝ) + 1) ^ (-s.re) := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_neg hpos.le,
      one_div]
  have hsum : Summable (fun n : ℕ => ‖1 / ((n : ℂ) + 1) ^ s‖) := by
    simp_rw [hterm]
    exact summable_shift hs
  calc ‖∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s‖ ≤ ∑' n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ :=
        norm_tsum_le_tsum_norm hsum
    _ = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) := by simp_rw [hterm]
    _ ≤ 1 + 1 / (s.re - 1) := tsum_rpow_le hs

/-- `π - 2 arctan T ≤ 2/T` for `T > 0`. -/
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

/-- `∫_{(-T,T]ᶜ} (1+t²)⁻¹ dt = π - 2 arctan T`. -/
lemma integral_compl_inv_one_add_sq {T : ℝ} (hT : 0 < T) :
    ∫ t in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹ = Real.pi - 2 * Real.arctan T := by
  have hS : ∫ t in Set.Ioc (-T) T, (1 + t ^ 2)⁻¹ = 2 * Real.arctan T := by
    rw [← intervalIntegral.integral_of_le (by linarith), integral_inv_one_add_sq, Real.arctan_neg]
    ring
  have := integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq, hS] at this
  linarith

/-- **Truncation** (n39) from **KernelDom** (n36). -/
theorem main (hK : KernelDom) : Truncation := by
  intro α h y u T hα1 hα2 hh0 hh1 hy hT
  set Z : ℝ := 1 + 1 / (α - 1) with hZ
  have hZpos : 0 < Z := by
    have : 0 < 1 / (α - 1) := by apply div_pos one_pos; linarith
    linarith
  set C : ℝ := Z * y ^ α * (16 / h) with hC
  have hCnn : 0 ≤ C := by positivity
  set f : ℝ → ℂ := fun t => F h y u ((α : ℂ) + (t : ℂ) * I) with hf
  -- the pointwise bound `‖F(α+it)‖ ≤ C (1+t²)⁻¹`
  have hbound : ∀ t : ℝ, ‖f t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    intro t
    have h1 : ‖riemannZeta ((α : ℂ) + (t : ℂ) * I - (u : ℂ) * I)‖ ≤ Z := by
      have hre : ((α : ℂ) + (t : ℂ) * I - (u : ℂ) * I).re = α := by simp
      have := norm_zeta_le (s := (α : ℂ) + (t : ℂ) * I - (u : ℂ) * I) (by rw [hre]; exact hα1)
      rw [hre] at this
      exact this
    have h2 : ‖(y : ℂ) ^ ((α : ℂ) + (t : ℂ) * I)‖ = y ^ α := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp
    have h3 : ‖ker h ((α : ℂ) + (t : ℂ) * I)‖ ≤ 16 / (h * (1 + t ^ 2)) :=
      hK h α t hh0 hh1 (by linarith) hα2
    have hft : f t = riemannZeta ((α : ℂ) + (t : ℂ) * I - (u : ℂ) * I) *
        (y : ℂ) ^ ((α : ℂ) + (t : ℂ) * I) * ker h ((α : ℂ) + (t : ℂ) * I) := rfl
    rw [hft, norm_mul, norm_mul, h2]
    have hpos1 : 0 < 1 + t ^ 2 := by positivity
    have h16 : 16 / (h * (1 + t ^ 2)) = (16 / h) * (1 + t ^ 2)⁻¹ := by
      field_simp
    calc ‖riemannZeta ((α : ℂ) + (t : ℂ) * I - (u : ℂ) * I)‖ * y ^ α *
          ‖ker h ((α : ℂ) + (t : ℂ) * I)‖ ≤ Z * y ^ α * (16 / (h * (1 + t ^ 2))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h3 (norm_nonneg _)
            (by positivity)
      _ = C * (1 + t ^ 2)⁻¹ := by rw [h16, hC]; ring
  -- continuity of the integrand
  have hcont : Continuous f := by
    have hlin : Continuous (fun t : ℝ => (α : ℂ) + (t : ℂ) * I) := by fun_prop
    have hz : Continuous (fun t : ℝ => riemannZeta ((α : ℂ) + (t : ℂ) * I - (u : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hne : (α : ℂ) + (t : ℂ) * I - (u : ℂ) * I ≠ 1 := by
        intro heq
        have := congrArg Complex.re heq
        simp at this
        linarith
      have hc : Continuous (fun t : ℝ => (α : ℂ) + (t : ℂ) * I - (u : ℂ) * I) := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (α : ℂ) + (t : ℂ) * I - (u : ℂ) * I) (x := t)
        (differentiableAt_riemannZeta hne).continuousAt hc.continuousAt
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
    exact (hz.mul hy').mul hk
  -- integrability
  have hg : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul C
  have hint : Integrable f :=
    hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  -- the difference is the integral over the complement of `(-T, T]`
  have hsplit : (∫ t : ℝ, f t) - vert α h y u T = ∫ t in (Set.Ioc (-T) T)ᶜ, f t := by
    have hv : vert α h y u T = ∫ t in Set.Ioc (-T) T, f t := by
      unfold vert
      rw [intervalIntegral.integral_of_le (by linarith)]
    rw [hv, ← integral_add_compl (measurableSet_Ioc) hint]
    ring
  -- the tail bound
  have htail : ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ ≤ C * (Real.pi - 2 * Real.arctan T) := by
    calc ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, C * (1 + t ^ 2)⁻¹ :=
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
  have hT2 : C * (Real.pi - 2 * Real.arctan T) ≤ C * (2 / T) := mul_le_mul_of_nonneg_left harc hCnn
  have hfinal : C * (2 / T) = 32 * (1 + 1 / (α - 1)) * y ^ α / (h * T) := by
    rw [hC, hZ]
    field_simp
    ring
  calc 1 / (2 * Real.pi) * ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖
        ≤ 1 * ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    _ ≤ C * (2 / T) := by rw [one_mul]; linarith
    _ = 32 * (1 + 1 / (α - 1)) * y ^ α / (h * T) := hfinal

end Trunc700
