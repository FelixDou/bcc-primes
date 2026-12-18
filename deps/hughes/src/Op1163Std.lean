import ThmCofPlan

/-!
# `ThmCofPlan.StdStart` (node n55)

`log y = o(y^κ)` as `y → ∞` (Mathlib `isLittleO_log_rpow_atTop`), composed with `log x → ∞`, gives
`|log log x| ≤ (|C_♭| + 1)⁻¹ (log x)^κ` for large `x`, hence `C_♭ log log x ≤ (log x)^κ`.
-/

namespace Op1163Std

theorem stdStart : ThmCofPlan.StdStart := by
  intro κ Cflat hκ
  have h1 := (isLittleO_log_rpow_atTop hκ).comp_tendsto Real.tendsto_log_atTop
  have h2 := h1.bound (c := 1 / (|Cflat| + 1)) (by positivity)
  have h3 : ∀ᶠ x in Filter.atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp (h2.and h3)
  refine ⟨x1, fun x hx => ?_⟩
  obtain ⟨hb, hL⟩ := hx1 x hx
  simp only [Function.comp] at hb
  have hLpos : 0 ≤ Real.log x ^ κ := Real.rpow_nonneg (by linarith) κ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hLpos] at hb
  have hC : |Cflat| * (1 / (|Cflat| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc Cflat * Real.log (Real.log x) ≤ |Cflat| * |Real.log (Real.log x)| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |Cflat| * (1 / (|Cflat| + 1) * Real.log x ^ κ) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = (|Cflat| * (1 / (|Cflat| + 1))) * Real.log x ^ κ := by ring
    _ ≤ 1 * Real.log x ^ κ := mul_le_mul_of_nonneg_right hC hLpos
    _ = Real.log x ^ κ := one_mul _

end Op1163Std
