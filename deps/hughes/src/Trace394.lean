import EngineHPieces

namespace Engine.Trace394

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι]

lemma real_mul_star (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  simpa only [starRingEnd_apply, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
    congrArg Complex.re (Complex.mul_conj z)

lemma rank_one_quadratic (v f : ι → ℂ) :
    (star f ⬝ᵥ (vecMulVec v (star v) *ᵥ f)).re = ‖star v ⬝ᵥ f‖ ^ 2 := by
  have hc : star (star v ⬝ᵥ f) = star f ⬝ᵥ v := by
    rw [star_dotProduct, star_star, dotProduct_comm]
  rw [vecMulVec_mulVec, dotProduct_smul]
  change ((star f ⬝ᵥ v) * (star v ⬝ᵥ f)).re = _
  rw [← hc, mul_comm]
  exact real_mul_star _

lemma supported_cauchy (v f : ι → ℂ) (S : Finset ι)
    (hf : ∀ i : ι, i ∉ S → f i = 0) :
    ‖star v ⬝ᵥ f‖ ^ 2 ≤ (∑ i ∈ S, ‖v i‖ ^ 2) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
  have hs : star v ⬝ᵥ f = ∑ i ∈ S, star (v i) * f i := by
    change (∑ i, star (v i) * f i) = _
    exact (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hf i hi, mul_zero])).symm
  rw [hs]
  have hn : ‖∑ i ∈ S, star (v i) * f i‖ ≤ ∑ i ∈ S, ‖v i‖ * ‖f i‖ := by
    simpa only [norm_mul, norm_star] using
      (norm_sum_le S (fun i => star (v i) * f i))
  calc
    ‖∑ i ∈ S, star (v i) * f i‖ ^ 2 ≤ (∑ i ∈ S, ‖v i‖ * ‖f i‖) ^ 2 := by
      gcongr
    _ ≤ (∑ i ∈ S, ‖v i‖ ^ 2) * ∑ i ∈ S, ‖f i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖v i‖) (fun i => ‖f i‖)

theorem main : Engine.HTrace := by
  intro ι _ _ M f S hM hf
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
  calc
    (star f ⬝ᵥ ((∑ k, vecMulVec (v k) (star (v k))) *ᵥ f)).re =
        ∑ k, ‖star (v k) ⬝ᵥ f‖ ^ 2 := by
      rw [sum_mulVec, dotProduct_sum]
      simp only [Complex.re_sum, rank_one_quadratic]
    _ ≤ ∑ k, (∑ i ∈ S, ‖v k i‖ ^ 2) * ∑ i ∈ S, ‖f i‖ ^ 2 := by
      exact Finset.sum_le_sum (fun k _ => supported_cauchy (v k) f S hf)
    _ = (∑ i ∈ S, ((∑ k, vecMulVec (v k) (star (v k))) i i).re) *
        ∑ i ∈ S, ‖f i‖ ^ 2 := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.sum_apply]
      simp only [Complex.re_sum, vecMulVec_apply, Pi.star_apply, real_mul_star]

end Engine.Trace394
