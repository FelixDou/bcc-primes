import RegFacts

namespace RegFacts

theorem nu250 : NuFact := by
  intro P hP
  have hnonneg : 0 ≤ ∑ p ∈ P, (1 / (p : ℝ)) :=
    Finset.sum_nonneg (fun p _ => by positivity)
  refine ⟨hnonneg, ?_⟩
  by_cases he : P = ∅
  · simp [he]
  have hpos : 0 < ∑ p ∈ P, (1 / (p : ℝ)) := by
    apply Finset.sum_pos
    · intro p hp
      exact one_div_pos.mpr (by exact_mod_cast (hP p hp).pos)
    · exact Finset.nonempty_iff_ne_empty.mpr he
  calc
    ∑ p ∈ P, ((∑ q ∈ P, (1 / (q : ℝ))) * ((p : ℝ) + 1))⁻¹
        = (∑ p ∈ P, (1 / ((p : ℝ) + 1))) / (∑ q ∈ P, (1 / (q : ℝ))) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro p _
          simp only [mul_inv_rev, one_div, div_eq_mul_inv, one_mul]
    _ ≤ (∑ p ∈ P, (1 / (p : ℝ))) / (∑ q ∈ P, (1 / (q : ℝ))) := by
      apply div_le_div_of_nonneg_right _ hnonneg
      apply Finset.sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le
      · exact_mod_cast (hP p hp).pos
      · linarith
    _ = 1 := div_self (ne_of_gt hpos)


end RegFacts
