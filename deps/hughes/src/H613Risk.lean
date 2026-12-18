import Mathlib
namespace HeadV613
open Finset
lemma sigma_fibre {K : ℕ} {β : Fin K → Type*} [∀ i, DecidableEq (β i)]
    (s : ∀ i, Finset (β i)) (i : Fin K) :
    ((univ.sigma s).filter (fun q => q.1 = i)).card = (s i).card := by
  classical
  have he : (univ.sigma s).filter (fun q => q.1 = i) =
      (s i).map (Function.Embedding.sigmaMk i) := by
    ext ⟨j,b⟩
    simp only [mem_filter, mem_sigma, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨hb, rfl⟩
      exact ⟨b,hb,rfl⟩
    · rintro ⟨c,hc,h⟩
      cases h
      exact ⟨hc,rfl⟩
  rw [he, card_map]
lemma sigma_product {K : ℕ} {β : Fin K → Type*} [∀ i, DecidableEq (β i)]
    (s : ∀ i, Finset (β i)) (f : (i : Fin K) → β i → ℕ) :
    (∏ q ∈ univ.sigma s, f q.1 q.2) = ∏ i, ∏ q ∈ s i, f i q := by
  exact Finset.prod_sigma _ _ _
lemma scale_root (M : ℝ) (hM : 0 ≤ M) : (M ^ (10 : ℕ)) ^ (1/10 : ℝ) = M := by
  simpa using Real.pow_rpow_inv_natCast hM (show (10 : ℕ) ≠ 0 by norm_num)
lemma scale_cube (M : ℝ) (hM : 0 ≤ M) : (M ^ (10 : ℕ)) ^ (3/10 : ℝ) = M^3 := by
  rw [← Real.rpow_natCast_mul hM]
  norm_num
end HeadV613
