import TypeIPieces972

/-! Proof of the frozen statement CofTypeITrunc959.HolderFourth (node n125).
 Fresh namespace; no frozen definition is restated. -/
noncomputable section
open Finset
namespace Gate981Holder

theorem holder_fourth : CofTypeITrunc959.HolderFourth := by
  intro S T a b hTS
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ : ℕ => (1 : ℝ)) (fun n => a n * b n)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq T (fun n => a n ^ 2) (fun n => b n ^ 2)
  have hA : (∑ n ∈ T, a n ^ 4) ≤ ∑ n ∈ S, a n ^ 4 :=
    sum_le_sum_of_subset_of_nonneg hTS (fun n _ _ => by positivity)
  have hB : (∑ n ∈ T, b n ^ 4) ≤ ∑ n ∈ S, b n ^ 4 :=
    sum_le_sum_of_subset_of_nonneg hTS (fun n _ _ => by positivity)
  have hsq : (∑ n ∈ T, (a n * b n) ^ 2) ^ 2 ≤
      (∑ n ∈ S, a n ^ 4) * (∑ n ∈ S, b n ^ 4) := by
    simp_rw [mul_pow] at ⊢
    have h2' : (∑ n ∈ T, a n ^ 2 * b n ^ 2) ^ 2 ≤
        (∑ n ∈ T, a n ^ 4) * (∑ n ∈ T, b n ^ 4) := by
      simpa only [← pow_mul] using h2
    exact h2'.trans (mul_le_mul hA hB (by positivity) (by positivity))
  have h1sq : ((∑ n ∈ T, a n * b n) ^ 2) ^ 2 ≤
      ((T.card : ℝ) * ∑ n ∈ T, (a n * b n) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  calc
    _ = ((∑ n ∈ T, a n * b n) ^ 2) ^ 2 := by ring
    _ ≤ ((T.card : ℝ) * ∑ n ∈ T, (a n * b n) ^ 2) ^ 2 := h1sq
    _ = (T.card : ℝ) ^ 2 * (∑ n ∈ T, (a n * b n) ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ (T.card : ℝ) ^ 2 * ((∑ n ∈ S, a n ^ 4) * (∑ n ∈ S, b n ^ 4)) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by ring

end Gate981Holder

