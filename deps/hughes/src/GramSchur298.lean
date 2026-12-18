import BoxB3

open Matrix
open scoped Matrix.Norms.L2Operator
namespace BoxB3

lemma hermitian_norm_le_rows {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (G : ℝ) (hG : 0 ≤ G)
    (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ G) : ‖M‖ ≤ G := by
  have hev : ∀ i, ‖(hM.eigenvalues i : ℂ)‖ ≤ G := by
    intro i
    have hspec : (hM.eigenvalues i : ℂ) ∈ spectrum ℂ M := by
      exact spectrum.algebraMap_mem ℂ (hM.eigenvalues_mem_spectrum_real i)
    have heig : Module.End.HasEigenvalue M.toLin' (hM.eigenvalues i : ℂ) := by
      apply Module.End.HasEigenvalue.of_mem_spectrum
      rwa [Matrix.spectrum_toLin']
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
    rw [mem_closedBall_iff_norm] at hk
    calc
      ‖(hM.eigenvalues i : ℂ)‖ ≤ ‖(hM.eigenvalues i : ℂ) - M k k‖ + ‖M k k‖ :=
        by simpa only [sub_add_cancel] using
          (norm_add_le ((hM.eigenvalues i : ℂ) - M k k) (M k k))
      _ ≤ (∑ j ∈ Finset.univ.erase k, ‖M k j‖) + ‖M k k‖ := add_le_add hk le_rfl
      _ = ∑ j, ‖M k j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ k)
      _ ≤ G := hrow k
  conv_lhs => rw [hM.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hG).2 hev

lemma bound_of_gram_rows {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) (G : ℝ) (hG : 0 ≤ G)
    (hrow : ∀ i, ∑ j, ‖(M * Mᴴ) i j‖ ≤ G) : Reg.IsBound M (Real.sqrt G) := by
  have hh : (M * Mᴴ).IsHermitian := by simp [Matrix.IsHermitian]
  have hn := hermitian_norm_le_rows (M * Mᴴ) hh G hG hrow
  have hsq : ‖M‖ ^ 2 ≤ G := by
    have he := Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at he
    rw [he] at hn
    simpa only [pow_two] using hn
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  have hx := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg _))).2 hx
  rw [mul_pow] at hs
  calc
    Reg.normSq (M *ᵥ x) = ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ m)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    _ ≤ ‖M‖ ^ 2 * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 := hs
    _ ≤ G * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (Real.sqrt G) ^ 2 * Reg.normSq x := by rw [Real.sq_sqrt hG, EuclideanSpace.norm_sq_eq]; rfl

end BoxB3
