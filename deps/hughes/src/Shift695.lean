import ZsRoute

/-!
# Shift (n40, the paper line 1096: "Move the line to Re s = 1 - δ₁. No pole is crossed"), unit

`ArcsZSRoute.Shift : ∀ σ₁ α h y u T, 0 < σ₁ → σ₁ ≤ α → 0 < h → 0 < y → 0 < T → T < u →
vert α h y u T = vert σ₁ h y u T + I * horiz σ₁ α h y u T`.
Cauchy's theorem on the closed rectangle `[σ₁, α] × [-T, T]` (Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, corners `σ₁ - iT`, `α + iT`). On the rectangle
`F(s) = ζ(s - iu) y^s W_h(s)` is complex differentiable: `Im(s - iu) ≤ T - u < 0`, so `s - iu ≠ 1`, the only pole
of `riemannZeta`; `y > 0` and `1 + h > 0`, so `y^s` and `(1+h)^{s+1}` are entire in `s`; and `Re s ≥ σ₁ > 0`, so the
denominator `h s (s + 1)` of `W_h` does not vanish. No `--uses`.
-/

namespace ZsShift695

open ArcsZS ArcsZSPlan ArcsZSRoute Complex Set

/-- `F h y u` is complex differentiable at every `s` with `Re s > 0` and `Im s < u` (for `h, y > 0`). -/
theorem differentiableAt_F (h y u : ℝ) (hh : 0 < h) (hy : 0 < y) (s : ℂ) (hs0 : 0 < s.re)
    (hsu : s.im < u) : DifferentiableAt ℂ (F h y u) s := by
  have hz : s - (u : ℂ) * I ≠ 1 := by
    intro e
    have := congrArg Complex.im e
    simp at this
    linarith
  have hs : s ≠ 0 := by
    intro e
    rw [e] at hs0
    simp at hs0
  have hs1 : s + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h1h : ((1 + h : ℝ) : ℂ) ≠ 0 := by
    have : (1 + h : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have dζ : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s - (u : ℂ) * I)) s :=
    (differentiableAt_riemannZeta hz).comp s (differentiableAt_id.sub (differentiableAt_const _))
  have dy : DifferentiableAt ℂ (fun s : ℂ => (y : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl hy')
  have dnum : DifferentiableAt ℂ (fun s : ℂ => ((1 + h : ℝ) : ℂ) ^ (s + 1) - 1) s :=
    ((differentiableAt_id.add (differentiableAt_const 1)).const_cpow (Or.inl h1h)).sub
      (differentiableAt_const 1)
  have dden : DifferentiableAt ℂ (fun s : ℂ => (h : ℂ) * s * (s + 1)) s := by fun_prop
  have dker : DifferentiableAt ℂ (fun s : ℂ => ker h s) s := by
    unfold ker
    exact dnum.div dden (mul_ne_zero (mul_ne_zero hh' hs) hs1)
  unfold F
  exact (dζ.mul dy).mul dker

/-- `ArcsZSRoute.Shift` holds. -/
theorem shift : Shift := by
  intro σ₁ α h y u T hσ₁ hσα hh hy hT hTu
  have hrect : DifferentiableOn ℂ (F h y u)
      (Set.uIcc (⟨σ₁, -T⟩ : ℂ).re (⟨α, T⟩ : ℂ).re ×ℂ Set.uIcc (⟨σ₁, -T⟩ : ℂ).im (⟨α, T⟩ : ℂ).im) := by
    intro s hs
    rw [mem_reProdIm] at hs
    obtain ⟨hre, him⟩ := hs
    dsimp only at hre him
    rw [uIcc_of_le hσα] at hre
    rw [uIcc_of_le (by linarith : -T ≤ T)] at him
    exact (differentiableAt_F h y u hh hy s (by linarith [hre.1]) (by linarith [him.2])).differentiableWithinAt
  have key := integral_boundary_rect_eq_zero_of_differentiableOn (F h y u) ⟨σ₁, -T⟩ ⟨α, T⟩ hrect
  dsimp only at key
  simp only [smul_eq_mul] at key
  unfold vert horiz
  linear_combination (-I) * key +
    ((∫ t in -T..T, F h y u ((α : ℂ) + (t : ℂ) * I)) -
      ∫ t in -T..T, F h y u ((σ₁ : ℂ) + (t : ℂ) * I)) * Complex.I_sq

end ZsShift695
