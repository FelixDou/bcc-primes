import RectInvDefs
open Complex

namespace P677R

/-- `∫_p^q a/(x² + a²) dx = arctan(q/a) - arctan(p/a)` for `a > 0`. -/
theorem int_a_div (a p q : ℝ) (ha : 0 < a) :
    ∫ x in p..q, a / (x ^ 2 + a ^ 2) = Real.arctan (q / a) - Real.arctan (p / a) := by
  have h : ∀ x : ℝ, a / (x ^ 2 + a ^ 2) = a⁻¹ * (1 / (1 + (x / a) ^ 2)) := by
    intro x
    have : 0 < x ^ 2 + a ^ 2 := by positivity
    field_simp
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x => 1 / (1 + x ^ 2)) ha.ne', integral_one_div_one_add_sq]
  rw [smul_eq_mul]
  field_simp

theorem ne_zero_of_im {x T : ℝ} (hT : T ≠ 0) : (x : ℂ) + (T : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hT this

theorem ne_zero_of_re {c y : ℝ} (hc : c ≠ 0) : (c : ℂ) + (y : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hc this

/-- The boundary integral of `s⁻¹` round the rectangle `[-c, c] × [-T, T]` is `2πi`,
in the form of `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
theorem rect_inv (c T : ℝ) (hc : 0 < c) (hT : 0 < T) :
    (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) - (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + (T : ℂ) * I))
      + I • (∫ y : ℝ in (-T)..T, 1 / ((c : ℂ) + (y : ℂ) * I))
      - I • (∫ y : ℝ in (-T)..T, 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I)) = 2 * Real.pi * I := by
  have hTn : (-T : ℝ) ≠ 0 := by linarith
  have hcn : (-c : ℝ) ≠ 0 := by linarith
  -- integrability
  have i1 : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) MeasureTheory.volume (-c) c :=
    (continuous_const.div (by fun_prop) (fun x => ne_zero_of_im hTn)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + (T : ℂ) * I)) MeasureTheory.volume (-c) c :=
    (continuous_const.div (by fun_prop) (fun x => ne_zero_of_im hT.ne')).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun y : ℝ => 1 / ((c : ℂ) + (y : ℂ) * I)) MeasureTheory.volume (-T) T :=
    (continuous_const.div (by fun_prop) (fun y => ne_zero_of_re hc.ne')).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun y : ℝ => 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I)) MeasureTheory.volume (-T) T :=
    (continuous_const.div (by fun_prop) (fun y => ne_zero_of_re hcn)).intervalIntegrable _ _
  -- horizontal pair
  have hH : (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      - (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + (T : ℂ) * I))
      = ((2 * (Real.arctan (c / T) - Real.arctan (-c / T)) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_sub i1 i2]
    have hpt : ∀ x : ℝ, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I) - 1 / ((x : ℂ) + (T : ℂ) * I)
        = (((2 * (T / (x ^ 2 + T ^ 2))) : ℝ) : ℂ) * I := by
      intro x
      have h1 := ne_zero_of_im (x := x) hTn
      have h2 := ne_zero_of_im (x := x) hT.ne'
      have h3 : ((x ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have : 0 < x ^ 2 + T ^ 2 := by positivity
        exact_mod_cast this.ne'
      have hab : ((x : ℂ) + ((-T : ℝ) : ℂ) * I) * ((x : ℂ) + (T : ℂ) * I) = ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination (-(T : ℂ) ^ 2) * I_sq
      rw [div_sub_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2), hab]
      have hne : x ^ 2 + T ^ 2 ≠ 0 := by positivity
      have hr : (2 * (T / (x ^ 2 + T ^ 2))) * (x ^ 2 + T ^ 2) = 2 * T := by field_simp
      calc 1 * ((x : ℂ) + (T : ℂ) * I) - ((x : ℂ) + ((-T : ℝ) : ℂ) * I) * 1 = ((2 * T : ℝ) : ℂ) * I := by
            push_cast; ring
        _ = _ := by rw [← hr]; push_cast; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, int_a_div T (-c) c hT]
  -- vertical pair
  have hV : I • (∫ y : ℝ in (-T)..T, 1 / ((c : ℂ) + (y : ℂ) * I))
      - I • (∫ y : ℝ in (-T)..T, 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I))
      = ((2 * (Real.arctan (T / c) - Real.arctan (-T / c)) : ℝ) : ℂ) * I := by
    rw [← smul_sub, ← intervalIntegral.integral_sub i3 i4]
    have hpt : ∀ y : ℝ, 1 / ((c : ℂ) + (y : ℂ) * I) - 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I)
        = (((2 * (c / (y ^ 2 + c ^ 2))) : ℝ) : ℂ) := by
      intro y
      have h1 := ne_zero_of_re (y := y) hc.ne'
      have h2 := ne_zero_of_re (y := y) hcn
      have h3 : ((y ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have : 0 < y ^ 2 + c ^ 2 := by positivity
        exact_mod_cast this.ne'
      have hab : ((c : ℂ) + (y : ℂ) * I) * (((-c : ℝ) : ℂ) + (y : ℂ) * I) = -((y ^ 2 + c ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination ((y : ℂ) ^ 2) * I_sq
      rw [div_sub_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2), hab]
      have hne : y ^ 2 + c ^ 2 ≠ 0 := by positivity
      have hr : (2 * (c / (y ^ 2 + c ^ 2))) * (y ^ 2 + c ^ 2) = 2 * c := by field_simp
      calc 1 * (((-c : ℝ) : ℂ) + (y : ℂ) * I) - ((c : ℂ) + (y : ℂ) * I) * 1 = -((2 * c : ℝ) : ℂ) := by
            push_cast; ring
        _ = _ := by rw [← hr]; push_cast; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, int_a_div c (-T) T hc,
      smul_eq_mul, mul_comm]
  -- combine
  have hsum : Real.arctan (c / T) + Real.arctan (T / c) = Real.pi / 2 := by
    have : T / c = (c / T)⁻¹ := by rw [inv_div]
    rw [this, Real.arctan_inv_of_pos (div_pos hc hT)]
    ring
  have e1 : -c / T = -(c / T) := by ring
  have e2 : -T / c = -(T / c) := by ring
  calc _ = ((∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
          - (∫ x : ℝ in (-c)..c, 1 / ((x : ℂ) + (T : ℂ) * I)))
          + (I • (∫ y : ℝ in (-T)..T, 1 / ((c : ℂ) + (y : ℂ) * I))
          - I • (∫ y : ℝ in (-T)..T, 1 / (((-c : ℝ) : ℂ) + (y : ℂ) * I))) := by ring
    _ = 2 * Real.pi * I := by
      rw [hH, hV, e1, e2, Real.arctan_neg, Real.arctan_neg]
      have : (4 * (Real.arctan (c / T) + Real.arctan (T / c)) : ℝ) = 2 * Real.pi := by
        rw [hsum]; ring
      have h' : ((2 * (Real.arctan (c / T) - -Real.arctan (c / T)) : ℝ) : ℂ) * I
          + ((2 * (Real.arctan (T / c) - -Real.arctan (T / c)) : ℝ) : ℂ) * I
          = ((4 * (Real.arctan (c / T) + Real.arctan (T / c)) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [h', this]
      push_cast
      ring

end P677R

namespace P677R

/-- `RectInv` holds. -/
theorem rectInv_holds : ArcsZSR.RectInv := fun c T hc hT => rect_inv c T hc hT

end P677R
