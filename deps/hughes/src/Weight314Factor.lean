import Weight314Base

namespace B2Weight314
open Reg Count Dirty
noncomputable section
open Classical
set_option maxHeartbeats 800000

/-- One arrival's factor, with the excited-set condition kept local to its band. -/
def localWeight (D : Setup) (I : Finset (Fin D.K)) (E : Finset D.S)
    (i : Fin D.K) (p : {p : D.S // D.band p = i}) : ℝ :=
  if i ∈ I then (if p.1 ∈ E then (D.V i)⁻¹ else 0) else nu D p.1

theorem point_product (D : Setup) (I : Finset (Fin D.K)) (E : Finset D.S)
    (b : Arrivals D) :
    (∏ i, localWeight D I E i (b i)) =
      if ∀ i ∈ I, (b i).1 ∈ E then
        (∏ i ∈ I, (D.V i)⁻¹) *
          ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu D (b i).1
      else 0 := by
  by_cases hb : ∀ i ∈ I, (b i).1 ∈ E
  · rw [if_pos hb]
    calc
      (∏ i, localWeight D I E i (b i)) =
          ∏ i, if i ∈ I then (D.V i)⁻¹ else nu D (b i).1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ I
        · simp [localWeight, hi, hb i hi]
        · simp [localWeight, hi]
      _ = _ := by rw [Finset.prod_ite]; simp
  · rw [if_neg hb]
    push_neg at hb
    obtain ⟨i, hi, hbi⟩ := hb
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [localWeight, hi, hbi])

/-- Exact cancellation of the omission average and finite distributivity over arrivals. -/
theorem sum_factorization (D : Setup) (I : Finset (Fin D.K)) (E : Finset D.S)
    (t : State D) :
    (∑ c : Omissions D t × Arrivals D,
      if ∀ i ∈ I, (c.2 i).1 ∈ E then
        (((D.J : ℝ) + 1) ^ D.K)⁻¹ * (∏ i ∈ I, (D.V i)⁻¹) *
          ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu D (c.2 i).1
      else 0) = ∏ i, ∑ p, localWeight D I E i p := by
  let avg : ℝ := (((D.J : ℝ) + 1) ^ D.K)⁻¹
  have havg : (Fintype.card (Omissions D t) : ℝ) * avg = 1 := by
    rw [omission_card]
    change (((D.J + 1) ^ D.K : ℕ) : ℝ) * (((D.J : ℝ) + 1) ^ D.K)⁻¹ = 1
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ (by positivity))
  calc
    _ = ∑ a : Omissions D t, ∑ b : Arrivals D,
        avg * (∏ i, localWeight D I E i (b i)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [point_product]
      dsimp only [avg]
      split_ifs <;> ring
    _ = (Fintype.card (Omissions D t) : ℝ) *
        (avg * ∑ b : Arrivals D, ∏ i, localWeight D I E i (b i)) := by
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ = ∑ b : Arrivals D, ∏ i, localWeight D I E i (b i) := by
      rw [← mul_assoc, havg, one_mul]
    _ = _ := (Fintype.prod_sum (fun i p => localWeight D I E i p)).symm

end
end B2Weight314
