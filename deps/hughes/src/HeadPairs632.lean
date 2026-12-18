import HeadCollision632

namespace HeadPairs632
open Dirty EngineEnd HeadWeights632 HeadCollision632
open scoped BigOperators
noncomputable section

lemma count_to_mass (X : Data) (hV : ∀ i, 0 < Vb X i) (Y : ℝ) (hY : 0 ≤ Y)
    (s : Finset (Tup X × Tup X))
    (hs : ∀ ab ∈ s, (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y) :
    ((∏ i, Vb X i ^ 2 : ℝ))⁻¹ * (s.card : ℝ) ≤
      16 * Y ^ 2 * ∑ ab ∈ s, wt X ab.1 * wt X ab.2 := by
  classical
  calc
    ((∏ i, Vb X i ^ 2 : ℝ))⁻¹ * (s.card : ℝ) =
        ∑ _ab ∈ s, ((∏ i, Vb X i ^ 2 : ℝ))⁻¹ := by simp [mul_comm]
    _ ≤ ∑ ab ∈ s, 16 * Y ^ 2 * (wt X ab.1 * wt X ab.2) := by
      apply Finset.sum_le_sum
      intro ab hab
      rw [wt_identity X hV ab.1 ab.2]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (wt_nonneg X _) (wt_nonneg X _))
      have hmul := mul_le_mul (hs ab hab).1 (hs ab hab).2
        (Nat.cast_nonneg (aval ab.2)) (by positivity : (0 : ℝ) ≤ 4 * Y)
      nlinarith
    _ = 16 * Y ^ 2 * ∑ ab ∈ s, wt X ab.1 * wt X ab.2 := by rw [Finset.mul_sum]

theorem main : EngineHeadPlan.PairCount := by
  classical
  intro X Y hY
  have hsum0 : 0 ≤ ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
      (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro p _
    exact one_div_nonneg.mpr (mul_nonneg (mul_nonneg (sq_nonneg _) (vb_nonneg X i)) (vb_nonneg X j))
  by_cases hv0 : ∃ i : Fin X.K, Vb X i = 0
  · obtain ⟨i, hi⟩ := hv0
    have hz : (∏ j : Fin X.K, Vb X j ^ 2 : ℝ) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    simp only [hz, inv_zero, zero_mul]
    exact ⟨by positivity, mul_nonneg (by positivity) hsum0⟩
  · have hV : ∀ i, 0 < Vb X i := fun i => lt_of_le_of_ne (vb_nonneg X i)
        (Ne.symm (fun hi => hv0 ⟨i, hi⟩))
    constructor
    · let s := Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)
      have hs : ∀ ab ∈ s, (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y :=
        fun ab hab => (Finset.mem_filter.mp hab).2
      have hm : (∑ ab ∈ s, wt X ab.1 * wt X ab.2) ≤ 1 := by
        calc
          (∑ ab ∈ s, wt X ab.1 * wt X ab.2) ≤
              ∑ ab : Tup X × Tup X, wt X ab.1 * wt X ab.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun ab _ _ => mul_nonneg (wt_nonneg X _) (wt_nonneg X _))
          _ = 1 := total_pair_mass X hV
      exact (count_to_mass X hV Y hY s hs).trans
        (by simpa using mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 16 * Y ^ 2))
    · let s := Finset.univ.filter (fun ab : Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)
      let b := Finset.univ.filter (fun ab : Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2))
      have hs : ∀ ab ∈ s, (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y :=
        fun ab hab => (Finset.mem_filter.mp hab).2.2
      have hsb : s ⊆ b := by
        intro ab hab
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2.1⟩
      have hm : (∑ ab ∈ s, wt X ab.1 * wt X ab.2) ≤
          ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
            (1 : ℝ) / ((p : ℝ)^2 * Vb X i * Vb X j) := by
        calc
          (∑ ab ∈ s, wt X ab.1 * wt X ab.2) ≤ ∑ ab ∈ b, wt X ab.1 * wt X ab.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsb
              (fun ab _ _ => mul_nonneg (wt_nonneg X _) (wt_nonneg X _))
          _ = (∑ ab : Tup X × Tup X,
              if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1 * wt X ab.2 else 0) := by
            exact Finset.sum_filter _ _
          _ ≤ _ := bad_mass X hV
      exact (count_to_mass X hV Y hY s hs).trans
        (mul_le_mul_of_nonneg_left hm (by positivity))

end
end HeadPairs632
