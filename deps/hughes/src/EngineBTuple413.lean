import EngineBParts

open scoped BigOperators
open Dirty

namespace EngineBTuple413

theorem band_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i := by
  exact Finset.sum_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))

theorem band_mass (X : Data) (i : Fin X.K) :
    (∑ p ∈ P X i, ((p : ℝ) * Vb X i)⁻¹) = if Vb X i = 0 then 0 else 1 := by
  classical
  by_cases h : Vb X i = 0
  · simp [h]
  · simp only [if_neg h, mul_inv_rev]
    rw [← Finset.mul_sum]
    have he : (∑ p ∈ P X i, (p : ℝ)⁻¹) = Vb X i := by simp [Vb, one_div]
    rw [he, inv_mul_cancel₀ h]

theorem tuple_pos (X : Data) (I : Finset (Fin X.K))
    (x : Fin X.K → ℕ) (hx : x ∈ TfTuples X I) : 0 < ∏ i, x i := by
  classical
  apply Finset.prod_pos
  intro i _
  have hi := Fintype.mem_piFinset.mp hx i
  by_cases h : i ∈ I
  · have : x i = 1 := Finset.mem_singleton.mp (by simpa [h] using hi)
    simp [this]
  · have hip : x i ∈ P X i := by simpa [h] using hi
    exact (Finset.mem_filter.mp hip).2.pos

theorem weight_nonneg (X : Data) (I : Finset (Fin X.K)) (x : Fin X.K → ℕ) :
    0 ≤ ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹ := by
  apply Finset.prod_nonneg
  intro i _
  exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (band_nonneg X i))

theorem tuple_mass (X : Data) (I : Finset (Fin X.K)) :
    (∑ x ∈ TfTuples X I,
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹) =
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
        (if Vb X i = 0 then (0 : ℝ) else 1) := by
  classical
  let g : Fin X.K → ℕ → ℝ := fun i p => if i ∈ I then 1 else ((p : ℝ) * Vb X i)⁻¹
  have hp (x : Fin X.K → ℕ) :
      (∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹) =
        ∏ i, g i (x i) := by
    simp [g, Finset.prod_filter, ite_not]
  simp_rw [hp]
  rw [TfTuples, ← Finset.prod_univ_sum]
  have hi (i : Fin X.K) :
      (∑ p ∈ (if i ∈ I then ({1} : Finset ℕ) else P X i), g i p) =
        if i ∈ I then 1 else (if Vb X i = 0 then 0 else 1) := by
    by_cases h : i ∈ I
    · simp [h, g]
    · simpa [h, g] using band_mass X i
  simp_rw [hi]
  simp [Finset.prod_filter, ite_not]

theorem main : EngineBParts.TupleWeights := by
  classical
  refine ⟨fun X i => ⟨band_nonneg X i, band_mass X i⟩, ?_⟩
  intro X I
  refine ⟨fun x hx => tuple_pos X I x hx, fun x _ => weight_nonneg X I x,
    tuple_mass X I, ?_⟩
  rw [tuple_mass X I]
  apply Finset.prod_le_one₀
  · intro i _
    split_ifs <;> norm_num
  · intro i _
    split_ifs <;> norm_num

end EngineBTuple413
