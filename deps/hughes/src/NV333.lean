import CleanC1

/-!
# Proof of `CleanC1.C1NonVac` (node n11)

Over the frozen `CleanC1.lean` (sha256 21099e4b...), which imports BoxB3.lean and RegDefs.lean.

* `gExample` is the indicator of `[-1, 1]` with value `1` (`gExample_eq`), so it is integrable,
 `∫ ‖g‖ = 2` and `∫ g = 2`.
* Real-valuedness, for every real `s`: under `v ↦ -v` (Lebesgue measure is negation invariant) the
 integrand `g(v) e(vs)` becomes its complex conjugate, because `g` is even and real and
 `e(-x) = conj (e x)`. Since the integral commutes with conjugation, `I(s) = conj I(s)`, so
 `Im I(s) = 0`. No Fourier inversion is used.
* Tail: for `0 < V ≤ 1` the tail integral is at most `∫ ‖g‖ = 2 ≤ 2 / V`; for `V > 1` the integrand
 vanishes on `{V < |v|}`, so the tail integral is `0 ≤ 2 / V`.
* `Outside 1 1 8 (1/2)`: the only denominator is `k = 1`, and `dZ (1/2 - h) = 1/2 > 2/8`.
* `psiExample 0 = 2`, hence `W k k = 2` (since `det(k,k) = 0`) and a nonzero entry exists.
-/

namespace NV333

open MeasureTheory CleanC1

/-- `gExample` is the indicator of `[-1, 1]` of the constant `1`. -/
theorem gExample_eq :
    gExample = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℂ)) := by
  funext v
  simp only [gExample, Set.indicator, Set.mem_Icc, abs_le]

theorem gExample_integrable : Integrable gExample := by
  rw [gExample_eq]
  exact (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const measure_Icc_lt_top.ne enorm_ne_top)

theorem norm_gExample (v : ℝ) :
    ‖gExample v‖ = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) v := by
  simp only [gExample, Set.indicator, Set.mem_Icc, abs_le]
  split_ifs <;> simp

theorem integral_norm_gExample : (∫ v : ℝ, ‖gExample v‖) = 2 := by
  have h : (fun v : ℝ => ‖gExample v‖) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) := by
    funext v
    exact norm_gExample v
  rw [h, integral_indicator measurableSet_Icc, setIntegral_const]
  simp [Real.volume_real_Icc]
  norm_num

theorem integral_gExample : (∫ v : ℝ, gExample v) = 2 := by
  rw [gExample_eq, integral_indicator measurableSet_Icc, setIntegral_const]
  simp [Real.volume_real_Icc]
  norm_num

/-- `e(-x) = conj (e x)`. -/
theorem e_neg (x : ℝ) : BoxB3.e (-x) = starRingEnd ℂ (BoxB3.e x) := by
  unfold BoxB3.e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem gExample_neg (v : ℝ) : gExample (-v) = gExample v := by
  simp only [gExample, abs_neg]

theorem gExample_conj (v : ℝ) : starRingEnd ℂ (gExample v) = gExample v := by
  unfold gExample
  split_ifs <;> simp

/-- Under `v ↦ -v` the integrand becomes its conjugate. -/
theorem integrand_neg (s v : ℝ) :
    gExample (-v) * BoxB3.e (-v * s) = starRingEnd ℂ (gExample v * BoxB3.e (v * s)) := by
  rw [map_mul, gExample_conj, gExample_neg, ← e_neg, neg_mul]

/-- The imaginary part of the Fourier integral vanishes at every real `s`. -/
theorem im_integral (s : ℝ) : (∫ v : ℝ, gExample v * BoxB3.e (v * s)).im = 0 := by
  have h : (∫ v : ℝ, gExample (-v) * BoxB3.e (-v * s)) =
      ∫ v : ℝ, gExample v * BoxB3.e (v * s) :=
    integral_neg_eq_self (fun v => gExample v * BoxB3.e (v * s)) volume
  simp_rw [integrand_neg] at h
  rw [integral_conj] at h
  exact Complex.conj_eq_iff_im.1 h

/-- The tail bound `∫_{|v| > V} ‖g‖ ≤ 2 / V` for every `V > 0`. -/
theorem tail_bound (V : ℝ) (hV : 0 < V) :
    (∫ v in {v : ℝ | V < |v|}, ‖gExample v‖) ≤ 2 / V := by
  by_cases h1 : V ≤ 1
  · calc (∫ v in {v : ℝ | V < |v|}, ‖gExample v‖) ≤ ∫ v : ℝ, ‖gExample v‖ :=
          setIntegral_le_integral gExample_integrable.norm
            (Filter.Eventually.of_forall (fun v => norm_nonneg _))
      _ = 2 := integral_norm_gExample
      _ ≤ 2 / V := by
          rw [le_div_iff₀ hV]
          linarith
  · have h1' : 1 < V := lt_of_not_ge h1
    rw [setIntegral_eq_zero_of_forall_eq_zero]
    · positivity
    · intro v hv
      have hv' : V < |v| := hv
      have hv1 : ¬ |v| ≤ 1 := by linarith
      simp [gExample, hv1]

theorem fourierHyp : FourierHyp psiExample gExample 2 2 := by
  refine ⟨gExample_integrable, ?_, integral_norm_gExample.le, tail_bound⟩
  intro s
  apply Complex.ext
  · simp [psiExample]
  · rw [Complex.ofReal_im, im_integral s]

theorem dZ_half_sub (h : ℤ) : BoxB3.dZ (1 / 2 - (h : ℝ)) = 1 / 2 := by
  unfold BoxB3.dZ
  have hr : round ((1 : ℝ) / 2 - h) = 1 - h := by
    rw [round_eq, show (1 : ℝ) / 2 - h + 1 / 2 = ((1 - h : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]
  rw [hr]
  push_cast
  rw [show (1 : ℝ) / 2 - h - (1 - h) = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]

theorem outside : Outside 1 1 8 (1 / 2) := by
  have r1 : Real.rpow 1 1 = 1 := by simp [Real.rpow_eq_pow]
  intro k hk1 hk h _
  rw [r1] at hk ⊢
  have hk' : k = 1 := le_antisymm (by exact_mod_cast hk) hk1
  subst hk'
  simp only [Nat.cast_one, div_one]
  rw [dZ_half_sub]
  norm_num

theorem hyp : Hyp 1 2 2 8 1 1 1 1 (1 / 2) psiExample gExample := by
  have h8 : (1 : ℝ) ≤ 1 * Real.rpow 8 (4 / 5 : ℝ) := by
    rw [one_mul, Real.rpow_eq_pow]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  exact ⟨by norm_num, le_rfl, by norm_num, le_rfl, le_rfl, by norm_num, h8, h8, outside,
    fourierHyp⟩

theorem psi0 : psiExample 0 = 2 := by
  simp only [psiExample, mul_zero, BoxB3.e, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    integral_gExample]
  norm_num

theorem Wdiag : ∀ k : R 1 1, W 8 (1 / 2) 1 1 psiExample k k = 2 := by
  intro k
  have hd : det ((k.1 : ℤ), (k.2 : ℤ)) ((k.1 : ℤ), (k.2 : ℤ)) = 0 := by
    simp [det, mul_comm]
  simp only [W, kernel, hd, Int.cast_zero, zero_div, psi0, mul_zero, BoxB3.e]
  simp

theorem mem0 : (0 : ℤ) ∈ BoxB3.symBox 1 := by
  simp [BoxB3.symBox]

/-- The frozen statement of node n11. -/
theorem c1NonVac : C1NonVac := by
  refine ⟨?_, ?_, ?_, ?_, im_integral, hyp, psi0, ⟨0, by rw [psi0]; norm_num⟩, Wdiag,
    ⟨⟨⟨0, mem0⟩, ⟨0, mem0⟩⟩, ⟨⟨0, mem0⟩, ⟨0, mem0⟩⟩, by rw [Wdiag]; norm_num⟩⟩
  · norm_num [gExample]
  · norm_num [gExample]
  · norm_num [gExample]
  · norm_num [gExample]

end NV333
