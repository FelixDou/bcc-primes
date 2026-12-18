import EngineHPieces

namespace Engine
open Matrix
open scoped ComplexOrder

private theorem sq_norm_dot {ι : Type} [Fintype ι] (f : ι → ℂ) :
    Reg.normSq f = (star f ⬝ᵥ f).re := by
  simp only [Reg.normSq, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp [Complex.mul_re, Complex.normSq_apply]

private theorem adjoint_quad {ι : Type} [Fintype ι]
    (U D : Matrix ι ι ℂ) (f : ι → ℂ) :
    star f ⬝ᵥ ((U * D * Uᴴ) *ᵥ f) =
      star (Uᴴ *ᵥ f) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ f)) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private theorem diagonal_quad {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) (g : ι → ℂ) :
    (star g ⬝ᵥ (diagonal (fun i => (t i : ℂ)) *ᵥ g)).re =
      ∑ i, ‖g i‖ ^ 2 * t i := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

/-- Simultaneous coordinates for every natural matrix power, including power zero. -/
theorem moment_spectral {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (f : ι → ℂ) (hM : M.PosSemidef) :
    ∃ (w t : ι → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ t i) ∧
      Reg.normSq f = ∑ i, w i ∧
      ∀ k : ℕ, (star f ⬝ᵥ ((M ^ k) *ᵥ f)).re = ∑ i, w i * t i ^ k := by
  let U := hM.1.eigenvectorUnitary
  let g : ι → ℂ := (U : Matrix ι ι ℂ)ᴴ *ᵥ f
  refine ⟨fun i => ‖g i‖ ^ 2, hM.1.eigenvalues,
    fun i => sq_nonneg _, hM.eigenvalues_nonneg, ?_, ?_⟩
  · change Reg.normSq f = Reg.normSq g
    rw [sq_norm_dot, sq_norm_dot]
    dsimp only [g]
    have hu : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self U
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  · intro k
    have hp : M ^ k = Unitary.conjStarAlgAut ℂ _ U
        (diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) ^ k) := by
      rw [map_pow, ← hM.1.spectral_theorem]
    rw [Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply] at hp
    change M ^ k = (U : Matrix ι ι ℂ) *
      diagonal ((RCLike.ofReal ∘ hM.1.eigenvalues) ^ k) * (U : Matrix ι ι ℂ)ᴴ at hp
    rw [hp, adjoint_quad]
    have hd : (RCLike.ofReal ∘ hM.1.eigenvalues) ^ k =
        (fun i => ((hM.1.eigenvalues i ^ k : ℝ) : ℂ)) := by
      ext i
      simp
    rw [hd, diagonal_quad]

end Engine
