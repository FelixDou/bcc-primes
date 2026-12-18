import EngineHPieces

namespace Engine

open Matrix
open scoped ComplexOrder

private theorem normSq_eq_re_dot {ι : Type} [Fintype ι] (f : ι → ℂ) :
    Reg.normSq f = (star f ⬝ᵥ f).re := by
  simp only [Reg.normSq, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp [Complex.mul_re, Complex.normSq_apply]

private theorem adjoint_dot {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℂ) (f h : ι → ℂ) :
    star (Aᴴ *ᵥ f) ⬝ᵥ h = star f ⬝ᵥ (A *ᵥ h) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

private theorem dot_cauchy {ι : Type} [Fintype ι] (f h : ι → ℂ) :
    ‖star f ⬝ᵥ h‖ ≤ Real.sqrt (Reg.normSq f) * Real.sqrt (Reg.normSq h) := by
  calc
    ‖star f ⬝ᵥ h‖ ≤ ∑ i, ‖star (f i) * h i‖ := norm_sum_le _ _
    _ = ∑ i, ‖f i‖ * ‖h i‖ := by simp only [norm_mul, norm_star]
    _ ≤ Real.sqrt (Reg.normSq f) * Real.sqrt (Reg.normSq h) := by
      simpa only [Reg.normSq] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖f i‖) (fun i => ‖h i‖)

private theorem sqrt_rpow {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    Real.sqrt (x ^ p) = x ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

private theorem pairing_of_moment {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (f h : ι → ℂ) (R : ℕ)
    (hN : 0 ≤ Reg.normSq f)
    (hM : 0 ≤ (star f ⬝ᵥ (((A * Aᴴ) ^ R) *ᵥ f)).re)
    (hm : (star f ⬝ᵥ ((A * Aᴴ) *ᵥ f)).re ≤
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
        (star f ⬝ᵥ (((A * Aᴴ) ^ R) *ᵥ f)).re ^ (1 / (R : ℝ))) :
    ‖star f ⬝ᵥ (A *ᵥ h)‖ ≤
      Real.sqrt (Reg.normSq h) * Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) *
        (star f ⬝ᵥ (((A * Aᴴ) ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ))) := by
  have hn : Reg.normSq (Aᴴ *ᵥ f) = (star f ⬝ᵥ ((A * Aᴴ) *ᵥ f)).re := by
    rw [normSq_eq_re_dot, adjoint_dot, Matrix.mulVec_mulVec]
  have hs := Real.sqrt_le_sqrt hm
  have he : (1 / (R : ℝ)) / 2 = 1 / (2 * (R : ℝ)) := by ring
  rw [Real.sqrt_mul (Real.rpow_nonneg hN _), sqrt_rpow hN, sqrt_rpow hM, he] at hs
  calc
    ‖star f ⬝ᵥ (A *ᵥ h)‖ = ‖star (Aᴴ *ᵥ f) ⬝ᵥ h‖ := congrArg norm (adjoint_dot A f h).symm
    _ ≤ Real.sqrt (Reg.normSq (Aᴴ *ᵥ f)) * Real.sqrt (Reg.normSq h) := dot_cauchy _ _
    _ = Real.sqrt (Reg.normSq h) * Real.sqrt ((star f ⬝ᵥ ((A * Aᴴ) *ᵥ f)).re) := by
      rw [hn, mul_comm]
    _ ≤ Real.sqrt (Reg.normSq h) *
        (Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) *
          (star f ⬝ᵥ (((A * Aᴴ) ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ)))) :=
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

theorem h_of (hm : HMoment) (ht : HTrace) : H := by
  constructor
  · intro ι _ _ A f h R hR
    have hB := Matrix.posSemidef_self_mul_conjTranspose A
    obtain ⟨ha, hN, hM, hzN, hzM⟩ := hm ι (A * Aᴴ) f R hB hR
    exact ⟨ha, pairing_of_moment A f h R hN hM ha,
      fun S hs => ht ι ((A * Aᴴ) ^ R) f S (hB.pow R) hs,
      hN, hM, hzN, hzM⟩
  · norm_num [Reg.normSq]

end Engine
