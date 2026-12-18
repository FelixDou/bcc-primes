import FoldKerInvFourier806

open MeasureTheory Complex Real FourierTransform

namespace FoldKer792806

/-- Pure order-2j bounds suffice for product order-j decay, with constant 4^j. -/
theorem product_weight_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    (1 + x) ^ j * (1 + y) ^ j ≤
      4 ^ j * (1 + x ^ (2 * j) + y ^ (2 * j)) := by
  let m := max 1 (max x y)
  have hm : 1 ≤ m := le_max_left _ _
  have hxm : x ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hym : y ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmn : 0 ≤ m := le_trans zero_le_one hm
  have h1 : (1 + x) ^ j ≤ (2 * m) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) j
  have h2 : (1 + y) ^ j ≤ (2 * m) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) j
  have h3 : m ^ (2 * j) ≤ 1 + x ^ (2 * j) + y ^ (2 * j) := by
    rcases le_total x y with hxy | hyx
    · by_cases h : 1 ≤ y
      · simp only [m, max_eq_right hxy, max_eq_right h]
        linarith [pow_nonneg hx (2 * j)]
      · have hy1 : y ≤ 1 := le_of_not_ge h
        simp only [m, max_eq_right hxy, max_eq_left hy1, one_pow]
        linarith [pow_nonneg hx (2 * j), pow_nonneg hy (2 * j)]
    · by_cases h : 1 ≤ x
      · simp only [m, max_eq_left hyx, max_eq_right h]
        linarith [pow_nonneg hy (2 * j)]
      · have hx1 : x ≤ 1 := le_of_not_ge h
        simp only [m, max_eq_left hyx, max_eq_left hx1, one_pow]
        linarith [pow_nonneg hx (2 * j), pow_nonneg hy (2 * j)]
  calc
    (1 + x) ^ j * (1 + y) ^ j ≤ (2 * m) ^ j * (2 * m) ^ j :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 4 ^ j * m ^ (2 * j) := by
      rw [← mul_pow]
      have he : (2 * m) * (2 * m) = 4 * m ^ 2 := by ring
      rw [he, mul_pow, ← pow_mul]
    _ ≤ 4 ^ j * (1 + x ^ (2 * j) + y ^ (2 * j)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)

theorem product_decay_of_pure {a C x y : ℝ} (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) (h0 : a ≤ C)
    (h1 : x ^ (2 * j) * a ≤ C) (h2 : y ^ (2 * j) * a ≤ C) :
    a ≤ (3 * 4 ^ j * C) * (1 + x) ^ (-(j : ℝ)) * (1 + y) ^ (-(j : ℝ)) := by
  have hp : 0 < (1 + x) ^ j * (1 + y) ^ j := by positivity
  have hb : ((1 + x) ^ j * (1 + y) ^ j) * a ≤ 3 * 4 ^ j * C := by
    calc
      _ ≤ (4 ^ j * (1 + x ^ (2 * j) + y ^ (2 * j))) * a :=
        mul_le_mul_of_nonneg_right (product_weight_le hx hy j) ha
      _ = 4 ^ j * (a + x ^ (2 * j) * a + y ^ (2 * j) * a) := by ring
      _ ≤ 4 ^ j * (C + C + C) := by gcongr
      _ = 3 * 4 ^ j * C := by ring
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + x), Real.rpow_natCast,
    Real.rpow_neg (by positivity : 0 ≤ 1 + y), Real.rpow_natCast]
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hp]
  simpa only [mul_comm] using hb

/-- A convenient stronger denominator, used only to establish integrability. -/
theorem inv_square_weight_le (x : ℝ) :
    (1 + |x|) ^ (-(2 : ℝ)) ≤ (1 + x ^ 2)⁻¹ := by
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + |x|), Real.rpow_two]
  apply inv_le_inv₀ (by positivity) (by positivity) |>.2
  nlinarith [abs_nonneg x, sq_abs x]

theorem integrable_scaled_weight {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => (1 + |x| / a) ^ (-(2 : ℝ))) := by
  have hi : Integrable (fun x : ℝ => (1 + (x / a) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div ha.ne'
  apply hi.mono'
  · have hc : Continuous (fun x : ℝ => 1 + |x| / a) := by fun_prop
    exact (hc.rpow_const (fun x => Or.inl (by positivity))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa only [abs_div, abs_of_pos ha] using inv_square_weight_le (x / a)

theorem integrable_of_pure_square {f : ℝ → ℂ} {C Λ : ℝ}
    (hc : Continuous f) (hΛ : 0 < Λ) (h0 : ∀ v : ℝ, ‖f v‖ ≤ C)
    (h2 : ∀ v : ℝ, (|v| / Λ) ^ 2 * ‖f v‖ ≤ C) : Integrable f := by
  have hi : Integrable (fun v : ℝ => (1 + (v / Λ) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hΛ.ne'
  apply (hi.const_mul (2 * C)).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + (v / Λ) ^ 2)]
  have hs : (|v| / Λ) ^ 2 = (v / Λ) ^ 2 := by simp only [div_pow, sq_abs]
  have hv := h2 v
  rw [hs] at hv
  nlinarith [h0 v]

/-- Product decay of order two gives precisely the unweighted product L1 clause.
No a.e.-only slice assertion is used. -/
theorem integrable_rescaled_of_decay (F : ℝ → ℝ → ℂ) {C Λ X : ℝ}
    (hF : Continuous (Function.uncurry F)) (hΛ : 0 < Λ) (hX : 0 < X)
    (hb : ∀ v s : ℝ, ‖F v s‖ ≤
      C * (1 + |v| / Λ) ^ (-(2 : ℝ)) * (1 + |s| / Λ) ^ (-(2 : ℝ))) :
    Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1) := by
  have h1 := integrable_scaled_weight hΛ
  have h2 : Integrable (fun t : ℝ => (1 + |t / X| / Λ) ^ (-(2 : ℝ))) :=
    h1.comp_div hX.ne'
  have hprod := (h1.mul_prod h2).const_mul C
  apply hprod.mono'
  · exact (hF.comp ((continuous_snd.div_const X).prodMk continuous_fst)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    calc
      ‖F (p.2 / X) p.1‖ ≤
          C * (1 + |p.2 / X| / Λ) ^ (-(2 : ℝ)) *
            (1 + |p.1| / Λ) ^ (-(2 : ℝ)) := hb _ _
      _ = C * ((1 + |p.1| / Λ) ^ (-(2 : ℝ)) *
            (1 + |p.2 / X| / Λ) ^ (-(2 : ℝ))) := by ring


end FoldKer792806
