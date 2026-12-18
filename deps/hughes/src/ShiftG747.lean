import MsChain

namespace MSShift747

open ArcsMSCore ArcsMSChain Complex Set

/-- The Mellin factors are holomorphic at every point of the right half-plane. -/
theorem differentiableAt_weight (h y : ℝ) (hh : 0 < h) (hy : 0 < y)
    (s : ℂ) (hs0 : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ z * ker h z) s := by
  have hs : s ≠ 0 := by
    intro he
    rw [he] at hs0
    simp at hs0
  have hs1 : s + 1 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hbase : ((1 + h : ℝ) : ℂ) ≠ 0 := by
    have hb : (1 + h : ℝ) ≠ 0 := by linarith
    exact_mod_cast hb
  have dy : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl hy')
  have dn : DifferentiableAt ℂ
      (fun z : ℂ => ((1 + h : ℝ) : ℂ) ^ (z + 1) - 1) s :=
    ((differentiableAt_id.add (differentiableAt_const 1)).const_cpow
      (Or.inl hbase)).sub (differentiableAt_const 1)
  have dd : DifferentiableAt ℂ (fun z : ℂ => (h : ℂ) * z * (z + 1)) s := by
    fun_prop
  have dk : DifferentiableAt ℂ (ker h) s := by
    unfold ker
    exact dn.div dd (mul_ne_zero (mul_ne_zero hh' hs) hs1)
  exact dy.mul dk

/-- Line 867: Cauchy's theorem, with bottom minus top horizontal integrals. -/
theorem shiftG : ShiftG := by
  intro G σ₁ α h y T hσ₁ hσα hh hy hT hG
  have hrect : DifferentiableOn ℂ (FG G h y)
      (Set.uIcc (⟨σ₁, -T⟩ : ℂ).re (⟨α, T⟩ : ℂ).re ×ℂ
        Set.uIcc (⟨σ₁, -T⟩ : ℂ).im (⟨α, T⟩ : ℂ).im) := by
    intro s hs
    have hsG : s ∈ (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T) := hs
    have hre := (mem_reProdIm.mp hsG).1
    rw [uIcc_of_le hσα] at hre
    have dw := differentiableAt_weight h y hh hy s (by linarith [hre.1])
    have dg : DifferentiableWithinAt ℂ
        (fun z : ℂ => G z * ((y : ℂ) ^ z * ker h z))
        (Set.uIcc σ₁ α ×ℂ Set.uIcc (-T) T) s :=
      (hG s hsG).mul dw.differentiableWithinAt
    change DifferentiableWithinAt ℂ
      (fun z : ℂ => G z * (y : ℂ) ^ z * ker h z) _ s
    simpa only [mul_assoc] using dg
  have key := integral_boundary_rect_eq_zero_of_differentiableOn
    (FG G h y) ⟨σ₁, -T⟩ ⟨α, T⟩ hrect
  dsimp only at key
  simp only [smul_eq_mul] at key
  unfold vertG horizG
  linear_combination (-I) * key +
    ((∫ v in -T..T, FG G h y ((α : ℂ) + (v : ℂ) * I)) -
      ∫ v in -T..T, FG G h y ((σ₁ : ℂ) + (v : ℂ) * I)) * Complex.I_sq

end MSShift747
